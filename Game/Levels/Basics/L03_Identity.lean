import Game.GroupTheory.Defs

World "Basics"
Level 3

Title "Identity"

Introduction "
A group `G` also contains an identity element,
which we denote as `one`.
In Lean's type theory syntax,
`one : G` says '`one` is a term of the type `G`'.
For now, we can think of 'types' as sets and 'terms' as their elements.

Multiplication `mul` and the identity `one` are related
by the following two rules.
```
  mul_one : ∀ (a : G), a * one = a
  one_mul : ∀ (a : G), one * a = a
```
They say that for any term `a` of type `G`,
multiplying `a` on either side by the identity `one` results
in just `a` itself.
"

open Group

Statement (G : Type) [hGroup : Group G] (a : G)
    : a * one = one * a := by
  Hint "Try rewriting using either `mul_one` or `one_mul`."
  Branch
    rw [mul_one]
    Hint (hidden := true) "Now try rewriting using `one_mul`."
    rw [one_mul]
  rw [one_mul]
  Hint (hidden := true) "Now try rewriting using `mul_one`."
  rw [mul_one]

Conclusion "Level completed!"

NewDefinition Group.one
NewTheorem Group.mul_one Group.one_mul
