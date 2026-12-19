import Game.GroupTheory.Defs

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
Let us first work on the second equality.
Try typing `have h1 := he one`.
You should see that `h1 : e * one = one` has now appeared in the list of assumptions.
The `have` tactic allows us to give a name `h1` to a proof we provide.
Here the proof we provide is `he one`,
which is `he` (the proof of a `∀` statement)
applied to the special case where `a` is the element `one`.

Now we can replace `one` with `e * one`.
Just using `rw [h1]` will not work,
since Lean will get stuck looking for `e * one` in the goal,
which is still `e = one`.

Instead, we can use the rewrite tactic backwards.
Try typing `rw [← h1]`.
To input the backwards arrow `←`, type 'backslash l'.
"

/--
The identity of a group is unique.
-/
TheoremDoc Group.eq_one_of_mul_left as "eq_one_of_mul_left"

Statement eq_one_of_mul_left (G : Type) [hGroup : Group G] (e : G)
    (he : ∀ a : G, e * a = a) :
    e = one := by
  have h1 := he one
  rw [← h1]
  Hint (hidden := true) "Try `rw [mul_one]`."
  rw [mul_one]

Conclusion "Level completed! We have proven a new theorem that we can use later."

NewDefinition Group.one
NewTheorem Group.eq_one_of_mul_left
NewTactic «have»

end Group
