package sjdb;

import java.util.ArrayList;
import java.util.Iterator;
import java.util.List;

public class Optimiser {

	private Catalogue cat;
	private Estimator estimator;

	public Optimiser(Catalogue cat) {
		this.cat = cat;
		this.estimator = new Estimator();
	}

	public Operator optimise(Operator plan) {
		// 1. Decompose the canonical plan into its components
		boolean hasProject = (plan instanceof Project);
		List<Attribute> projectAttrs = new ArrayList<>();
		List<Predicate> predicates = new ArrayList<>();
		List<Relation> relations = new ArrayList<>();
		decompose(plan, projectAttrs, predicates, relations);

		// 2. Separate value predicates (attr=val) from attribute predicates (attr=attr)
		List<Predicate> valPreds = new ArrayList<>();
		List<Predicate> attrPreds = new ArrayList<>();
		for (Predicate p : predicates) {
			if (p.equalsValue()) {
				valPreds.add(p);
			} else {
				attrPreds.add(p);
			}
		}

		// 3. Build a scan/select sub-tree for each relation, applying applicable val predicates
		List<Operator> subTrees = new ArrayList<>();
		for (Relation rel : relations) {
			Operator op = new Scan((NamedRelation) rel);
			op.accept(estimator);

			for (Predicate p : valPreds) {
				if (rel.getAttributes().contains(p.getLeftAttribute())) {
					op = new Select(op, new Predicate(
							new Attribute(p.getLeftAttribute().getName()),
							p.getRightValue()));
					op.accept(estimator);
				}
			}
			subTrees.add(op);
		}

		// 4. Sort sub-trees by tuple count ascending (smallest first)
		subTrees.sort((a, b) -> a.getOutput().getTupleCount() - b.getOutput().getTupleCount());

		// 5. Greedy join ordering: build a left-deep tree
		List<Predicate> unusedAttrPreds = new ArrayList<>(attrPreds);
		Operator current = subTrees.get(0);
		List<Operator> remaining = new ArrayList<>(subTrees.subList(1, subTrees.size()));

		while (!remaining.isEmpty()) {
			Operator bestNext = null;
			Predicate bestPred = null;
			int bestSize = Integer.MAX_VALUE;

			for (Operator next : remaining) {
				// Find attr=attr predicates connecting current and next
				List<Predicate> joinPreds = findJoinPredicates(current, next, unusedAttrPreds);

				if (!joinPreds.isEmpty()) {
					Predicate chosenPred = mostSelective(current, next, joinPreds);
					int size = estimateJoinSize(current, next, chosenPred);
					if (size < bestSize) {
						bestSize = size;
						bestNext = next;
						bestPred = chosenPred;
					}
				} else {
					int size = current.getOutput().getTupleCount() * next.getOutput().getTupleCount();
					if (size < bestSize) {
						bestSize = size;
						bestNext = next;
						bestPred = null;
					}
				}
			}

			remaining.remove(bestNext);

			if (bestPred != null) {
				unusedAttrPreds.remove(bestPred);
				// Apply any remaining join predicates between the same pair as Selects
				List<Predicate> extraPreds = findJoinPredicates(current, bestNext, unusedAttrPreds);
				current = new Join(current, bestNext,
						new Predicate(new Attribute(bestPred.getLeftAttribute()),
								new Attribute(bestPred.getRightAttribute())));
				current.accept(estimator);
				for (Predicate extra : extraPreds) {
					unusedAttrPreds.remove(extra);
					current = new Select(current,
							new Predicate(new Attribute(extra.getLeftAttribute()),
									new Attribute(extra.getRightAttribute())));
					current.accept(estimator);
				}
			} else {
				current = new Product(current, bestNext);
				current.accept(estimator);
			}

			// Apply any attr predicates whose both attributes are now available
			Iterator<Predicate> it = unusedAttrPreds.iterator();
			while (it.hasNext()) {
				Predicate p = it.next();
				Relation out = current.getOutput();
				if (out.getAttributes().contains(p.getLeftAttribute())
						&& out.getAttributes().contains(p.getRightAttribute())) {
					current = new Select(current,
							new Predicate(new Attribute(p.getLeftAttribute()),
									new Attribute(p.getRightAttribute())));
					current.accept(estimator);
					it.remove();
				}
			}
		}

		// 6. Apply any remaining attr predicates (should be none in valid plans)
		for (Predicate p : unusedAttrPreds) {
			current = new Select(current,
					new Predicate(new Attribute(p.getLeftAttribute()),
							new Attribute(p.getRightAttribute())));
			current.accept(estimator);
		}

		// 7. Apply the projection (only if the canonical plan had one)
		if (hasProject) {
			List<Attribute> freshAttrs = new ArrayList<>();
			for (Attribute a : projectAttrs) {
				freshAttrs.add(new Attribute(a));
			}
			current = new Project(current, freshAttrs);
			current.accept(estimator);
		}

		return current;
	}

	/**
	 * Walk the canonical plan tree and extract the project attribute list,
	 * all predicate from Select nodes, and all NamedRelations from Scan nodes.
	 */
	private void decompose(Operator op, List<Attribute> projectAttrs,
			List<Predicate> predicates, List<Relation> relations) {
		if (op instanceof Project) {
			projectAttrs.addAll(((Project) op).getAttributes());
			decompose(((Project) op).getInput(), projectAttrs, predicates, relations);
		} else if (op instanceof Select) {
			predicates.add(((Select) op).getPredicate());
			decompose(((Select) op).getInput(), projectAttrs, predicates, relations);
		} else if (op instanceof Product) {
			decompose(((Product) op).getLeft(), projectAttrs, predicates, relations);
			decompose(((Product) op).getRight(), projectAttrs, predicates, relations);
		} else if (op instanceof Scan) {
			relations.add(((Scan) op).getRelation());
		}
	}

	/**
	 * Return all predicates from the candidate list that connect left and right
	 * (an attribute from each side), handling arbitrary predicate attribute ordering.
	 */
	private List<Predicate> findJoinPredicates(Operator left, Operator right,
			List<Predicate> candidates) {
		List<Predicate> result = new ArrayList<>();
		Relation leftRel = left.getOutput();
		Relation rightRel = right.getOutput();
		for (Predicate p : candidates) {
			boolean leftHasLeft = leftRel.getAttributes().contains(p.getLeftAttribute());
			boolean leftHasRight = leftRel.getAttributes().contains(p.getRightAttribute());
			boolean rightHasLeft = rightRel.getAttributes().contains(p.getLeftAttribute());
			boolean rightHasRight = rightRel.getAttributes().contains(p.getRightAttribute());
			if ((leftHasLeft && rightHasRight) || (leftHasRight && rightHasLeft)) {
				result.add(p);
			}
		}
		return result;
	}

	/**
	 * Among a set of join predicates connecting left and right, return the most
	 * selective one (the predicate that yields the smallest join output).
	 */
	private Predicate mostSelective(Operator left, Operator right, List<Predicate> preds) {
		Predicate best = null;
		int bestSize = Integer.MAX_VALUE;
		for (Predicate p : preds) {
			int size = estimateJoinSize(left, right, p);
			if (size < bestSize) {
				bestSize = size;
				best = p;
			}
		}
		return best;
	}

	/**
	 * Estimate T(left join right on pred), handling arbitrary predicate attribute ordering.
	 */
	private int estimateJoinSize(Operator left, Operator right, Predicate pred) {
		Relation leftRel = left.getOutput();
		Relation rightRel = right.getOutput();
		Attribute leftJoinAttr, rightJoinAttr;
		if (leftRel.getAttributes().contains(pred.getLeftAttribute())) {
			leftJoinAttr = leftRel.getAttribute(pred.getLeftAttribute());
			rightJoinAttr = rightRel.getAttribute(pred.getRightAttribute());
		} else {
			leftJoinAttr = leftRel.getAttribute(pred.getRightAttribute());
			rightJoinAttr = rightRel.getAttribute(pred.getLeftAttribute());
		}
		int maxV = Math.max(leftJoinAttr.getValueCount(), rightJoinAttr.getValueCount());
		return (leftRel.getTupleCount() * rightRel.getTupleCount()) / maxV;
	}
}
