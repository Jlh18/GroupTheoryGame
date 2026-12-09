import Game.Metadata

World "Basics"
Level 2

Title "The identity element"

Introduction "
In set theory a group is a set `G` with several things in it,
including a multiplication operation, an identity element,
and an inverse.
For now,
let us just look at how multiplication works.

If `a` and `b` are elements of the set `G`,
then the multiplication of `a` with `b` is denoted by `a * b`
or `mul a b`,
and is also an element of `G`.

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
You can see all this information under 'Objects:'
and 'Assumptions'.

Our goal is to show that `(a * b) * c = d`
(this is displayed to the right of your assumptions).
Try typing `rw [mul_assoc]`,
and then hit 'Execute'.
If you look closely at the goal,
you should see that the tactic `rw [mul_assoc]`
changed the goal from `(a * b) * c = d` to `a * (b * c) = d`.
You can now rewrite using the assumption `h`
to finish the proof.
"

class MyGroup (G : Type) where
  one : G
  mul (a b : G) : G
  inv (a : G) : G
  mul_assoc : ∀ (a b c : G), mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ (a : G), mul a one = a
  one_mul : ∀ (a : G), mul one a = a
  mul_inv : ∀ (a : G), mul a (inv a) = one
  inv_mul : ∀ (a : G), mul (inv a) a = one

open MyGroup

infix:90 " * " => mul

/--
If `a` and `b` are elements of the set `G`,
then the multiplication of `a` with `b` is denoted by `a * b`
or `mul a b`,
and is also an element of `G`.
-/
DefinitionDoc MyGroup.mul as "*"

/--
Multiplication in a group satisfies an associativity axiom,
which is called `mul_assoc` in Lean.
It says that for all `a`, `b` and `c` in `G`,
`(a * b) * c = a * (b * c)`.

```
  mul_assoc : ∀ (a b c : G), (a * b) * c = a * (b * c)
```
-/
TheoremDoc MyGroup.mul_assoc as "mul_assoc"

Statement (G : Type) [MyGroup G] (a b c d : G)
    (h : a * (b * c) = d) : (a * b) * c = d := by
  rw [mul_assoc]
  Hint "Try writing `rw [h]` now."
  rw [h]

Conclusion "Level completed!"

NewDefinition Add MyGroup.mul
NewTactic rw
NewTheorem MyGroup.mul_assoc
