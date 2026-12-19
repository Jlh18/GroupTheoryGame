import Game.Metadata

class Group (G : Type) where
  one : G
  mul (a b : G) : G
  inv (a : G) : G
  mul_assoc : ∀ (a b c : G), mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ (a : G), mul a one = a
  one_mul : ∀ (a : G), mul one a = a
  mul_inv : ∀ (a : G), mul a (inv a) = one
  inv_mul : ∀ (a : G), mul (inv a) a = one

open Group

infix:90 " * " => mul
postfix:95 "⁻¹" => inv

/--
The identity element of a group is denoted by `one`.
-/
DefinitionDoc Group.one as "one"

/--
If `a` and `b` are elements of the set `G`,
then the multiplication of `a` with `b` is denoted by `a * b`
or `mul a b`,
and is also an element of `G`.
-/
DefinitionDoc Group.mul as "*"

/--
If `a` is an element of the set `G`,
then the inverse of `a` is denoted by `a⁻¹` or `inv a`,
and is also an element of `G`.
-/
DefinitionDoc Group.inv as "⁻¹"

/--
Multiplication in a group is associative.
-/
TheoremDoc Group.mul_assoc as "mul_assoc"

/--
In a group, multipliying by the identity on the right
does nothing.
-/
TheoremDoc Group.mul_one as "mul_one"

/--
In a group, multiplying by the identity on the left
does nothing.
-/
TheoremDoc Group.one_mul as "one_mul"

/--
In a group, multiplying an element with its inverse on the right
produces the identity.
-/
TheoremDoc Group.mul_inv as "mul_inv"

/--
In a group, multiplying an element with its inverse on the left
produces the identity.
-/
TheoremDoc Group.inv_mul as "inv_mul"
