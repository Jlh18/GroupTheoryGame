import Game.Levels.Basics.L04_IdentityUnique

namespace Group

World "Basics"
Level 5

Title "Uniqueness of the identity"

Introduction "
Try the other (similar) proof!

If you are wondering why the theorem is named that way:
we are following Mathlib's naming conventions.
Mathlib is a big library of Lean definitions and proofs.
To make theorems easier to find in the library,
theorems are named in a specific style.
For now, just remember that the conclusion of the thoerem
comes before the 'of' in the name and the assumptions of the theorem come after the 'of'.
"

/--
The identity of a group is unique.
-/
TheoremDoc Group.eq_one_of_mul_right as "eq_one_of_mul_right"

Statement eq_one_of_mul_right (G : Type) [hGroup : Group G] (e : G)
    (he : ∀ a : G, a * e = a) :
    e = one := by
  Hint (hidden := true) "Try first proving that `one * e = one`."
  Hint (hidden := true) "Try `h1 := he one`."
  have h1 := he one
  rw [← h1]
  Hint (hidden := true) "Try `rw [mul_one]`."
  rw [one_mul]

Conclusion "Level completed!"

NewDefinition Group.one
NewTheorem Group.eq_one_of_mul_right
NewTactic «have»

end Group
