package sjdb;

import java.util.List;
import java.util.ArrayList;
import java.util.Iterator;

public class Estimator implements PlanVisitor {


	public Estimator() {
		// empty constructor
	}

	/* 
	 * Create output relation on Scan operator
	 *
	 * Example implementation of visit method for Scan operators.
	 */
	public void visit(Scan op) {
		Relation input = op.getRelation();
		Relation output = new Relation(input.getTupleCount());
		
		Iterator<Attribute> iter = input.getAttributes().iterator();
		while (iter.hasNext()) {
			output.addAttribute(new Attribute(iter.next()));
		}
		
		op.setOutput(output);
	}

	public void visit(Project op) {
		Relation input = op.getInput().getOutput();
		Relation output = new Relation(input.getTupleCount());

		Iterator<Attribute> iter = op.getAttributes().iterator();
		while (iter.hasNext()) {
			output.addAttribute(new Attribute(input.getAttribute(iter.next())));
		}

		op.setOutput(output);
	}

	public void visit(Select op) {
		Relation input = op.getInput().getOutput();
		Predicate pred = op.getPredicate();
		int tupleCount;
		Relation output;

		if (pred.equalsValue()) {
			// attr=val: T = T(R)/V(R,A), V(A) = 1
			Attribute a = input.getAttribute(pred.getLeftAttribute());
			tupleCount = input.getTupleCount() / a.getValueCount();
			output = new Relation(tupleCount);
			Iterator<Attribute> iter = input.getAttributes().iterator();
			while (iter.hasNext()) {
				Attribute attr = iter.next();
				if (attr.equals(pred.getLeftAttribute())) {
					output.addAttribute(new Attribute(attr.getName(), 1));
				} else {
					output.addAttribute(new Attribute(attr));
				}
			}
		} else {
			// attr=attr: T = T(R)/max(V(R,A),V(R,B)), V(A)=V(B)=min(V(R,A),V(R,B))
			Attribute a = input.getAttribute(pred.getLeftAttribute());
			Attribute b = input.getAttribute(pred.getRightAttribute());
			int maxV = Math.max(a.getValueCount(), b.getValueCount());
			int minV = Math.min(a.getValueCount(), b.getValueCount());
			tupleCount = input.getTupleCount() / maxV;
			output = new Relation(tupleCount);
			Iterator<Attribute> iter = input.getAttributes().iterator();
			while (iter.hasNext()) {
				Attribute attr = iter.next();
				if (attr.equals(pred.getLeftAttribute()) || attr.equals(pred.getRightAttribute())) {
					output.addAttribute(new Attribute(attr.getName(), minV));
				} else {
					output.addAttribute(new Attribute(attr));
				}
			}
		}

		op.setOutput(output);
	}

	public void visit(Product op) {
		Relation left = op.getLeft().getOutput();
		Relation right = op.getRight().getOutput();
		int tupleCount = left.getTupleCount() * right.getTupleCount();
		Relation output = new Relation(tupleCount);

		Iterator<Attribute> iter = left.getAttributes().iterator();
		while (iter.hasNext()) {
			output.addAttribute(new Attribute(iter.next()));
		}
		iter = right.getAttributes().iterator();
		while (iter.hasNext()) {
			output.addAttribute(new Attribute(iter.next()));
		}

		op.setOutput(output);
	}

	public void visit(Join op) {
		Relation left = op.getLeft().getOutput();
		Relation right = op.getRight().getOutput();
		Predicate pred = op.getPredicate();

		// Determine which join attribute belongs to which side
		// (predicate attribute ordering is not guaranteed)
		Attribute leftJoinAttr, rightJoinAttr;
		if (left.getAttributes().contains(pred.getLeftAttribute())) {
			leftJoinAttr = left.getAttribute(pred.getLeftAttribute());
			rightJoinAttr = right.getAttribute(pred.getRightAttribute());
		} else {
			leftJoinAttr = left.getAttribute(pred.getRightAttribute());
			rightJoinAttr = right.getAttribute(pred.getLeftAttribute());
		}

		int maxV = Math.max(leftJoinAttr.getValueCount(), rightJoinAttr.getValueCount());
		int minV = Math.min(leftJoinAttr.getValueCount(), rightJoinAttr.getValueCount());
		int tupleCount = (left.getTupleCount() * right.getTupleCount()) / maxV;
		Relation output = new Relation(tupleCount);

		Iterator<Attribute> iter = left.getAttributes().iterator();
		while (iter.hasNext()) {
			Attribute attr = iter.next();
			if (attr.equals(pred.getLeftAttribute()) || attr.equals(pred.getRightAttribute())) {
				output.addAttribute(new Attribute(attr.getName(), minV));
			} else {
				output.addAttribute(new Attribute(attr));
			}
		}
		iter = right.getAttributes().iterator();
		while (iter.hasNext()) {
			Attribute attr = iter.next();
			if (attr.equals(pred.getLeftAttribute()) || attr.equals(pred.getRightAttribute())) {
				output.addAttribute(new Attribute(attr.getName(), minV));
			} else {
				output.addAttribute(new Attribute(attr));
			}
		}

		op.setOutput(output);
	}
}
