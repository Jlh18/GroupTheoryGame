import Game.GroupTheory.Defs

World "Basics"
Level 2

Title "Associativity"

Introduction "
A group is a set `G` with several things in it,
including a multiplication operation, an identity element,
and an inverse.
For now,
let's just look at how multiplication works.

If `a` and `b` are elements of the set `G`,
then the multiplication of `a` with `b` is denoted by `a * b`
or `mul a b`,
and is also an element of `G`.
This is also known as a 'binary operation' on `G`.

Multiplication in a group satisfies an associativity axiom,
which is called `mul_assoc` in Lean.
It says that for all `a`, `b` and `c` in `G`,
`(a * b) * c = a * (b * c)`.

```
  mul_assoc : ∀ (a b c : G), (a * b) * c = a * (b * c)
```

To test this out,
let's assume that we have elements `a`, `b`, `c` and `d` of
a group `G`.
Let's also assume we have a proof that `a * (b * c) = d`.
Let's call that proof `h`.
You can see all this information under 'Objects'
and 'Assumptions'.

Our goal is to show that `(a * b) * c = d`
(this is displayed to the right of your assumptions).
Try typing `rw [mul_assoc]`,
and then hit 'Execute'.
This is the `rewrite` tactic.
If you look closely at the goal,
you should see that it changed the goal from `(a * b) * c = d` to `a * (b * c) = d`.
You can now rewrite using the assumption `h` to finish the proof.
"

open Group

Statement (G : Type) [hGroup : Group G] (a b c d : G)
    (h : a * (b * c) = d) : (a * b) * c = d := by
  rw [mul_assoc]
  Hint "Try writing `rw [h]` now."
  rw [h]

Conclusion "Level completed!"

NewDefinition Group.mul
NewTactic rw
NewTheorem Group.mul_assoc
