import Game.Levels.Basics.L05_IdentityUnique

namespace Group

World "Basics"
Level 6

Title "Inverse"

Introduction "
For a term `a` in a group `G`
(again, you can think of `a` as an element of the set `G`),
the inverse of `a` is denoted by `a⁻¹`,
and is also a term in `G`.

The inverse satisfies two rules.
```
  mul_inv : ∀ (a : G), a * a⁻¹ = one
  inv_mul : ∀ (a : G), a⁻¹ * a = one
```
They say that for any term `a` of type `G`,
multiplying `a` on either side by the inverse of `a` results
in the identity.

Let's show that the inverse is characterised
uniquely by either of these conditions:
if `i` is a term in `G` such that
`i * a = one` then `i = a⁻¹`.

To write `⁻¹` type 'backslash minus 1'.
"

/-- Left inverses are unique. -/
TheoremDoc Group.eq_inv_of_mul_eq_one_left as "eq_inv_of_mul_eq_one_left"

Statement eq_inv_of_mul_eq_one_left (G : Type) [hGroup : Group G]
    (i : G) (a : G) (hi : i * a = one) :
    i = a⁻¹ := by
  Hint (hidden := true) "
  ```
    i = i * one = i * (a * a⁻¹) = (i * a) * a⁻¹ = one * a⁻¹ = a⁻¹
  ```
  "
  Hint (hidden := true) "Try `have h1 := one_mul (a⁻¹)`."
  have h1 := one_mul (a⁻¹)
  Hint (hidden := true) "Try replacing `a⁻¹` in the goal with `one * a⁻¹`."
  rw [← h1]
  Hint (hidden := true) "Try replacing `one` in the goal with `i * a`."
  rw [← hi]
  rw [mul_assoc]
  rw [mul_inv]
  rw [mul_one]

Conclusion "Level completed!"

NewDefinition Group.inv
NewTheorem Group.mul_inv Group.inv_mul

end Group
