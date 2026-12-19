import Game.Group.Defs

namespace Group

World "Basics"
Level 4

Title "Uniqueness of the identity"

Introduction "
Suppose `e` is another term in the group `G`
such that, just like the identity,
for every term `a` in `G`, we have `e * a = a`.
Let us call the proof of this fact `he`.
```
  he : ∀ a : G, e * a = a
```
We show that `e` must be equal to the identity.

We would like to write a chain of equalities.
```
  e = e * one = one
```
Let us first work on the first equality.
The `have` tactic can help us create an intermediate goal.
Try typing `have h : e = e * one`.
You should now have two goals.
One is to prove `e = e * one` from the original assumptions,
and the other is to prove the original goal with the additional assumption
`h : e = e * one`.
"

/--
The identity of a group is unique.
-/
TheoremDoc Group.eq_one_of_mul_left as "eq_one_of_mul_left"

Statement eq_one_of_mul_left (G : Type) [hGroup : Group G] (e : G)
    (he : ∀ a : G, e * a = a) :
    e = one := by
  have h : e = e * one
  · Hint (hidden := true) "Try `rw [mul_one]`."
    rw [mul_one]
  Hint (hidden := true) "Try `rw [h]`."
  rw [h]
  Hint (hidden := true) "Try `rw [he]`."
  rw [he]

Conclusion "Level completed! We have proven a new theorem that we can use later.
You can find it in the inventory on the right hand side."

NewDefinition Group.one
NewTheorem Group.eq_one_of_mul_left
NewTactic «have»

end Group
