/-!
# Identity of terms, and a quantity that can change

`term_eq_self` is `a = a` by `rfl`. That equates a term of a type with itself.
It does not say that a physical thing never changes.

Trotsky's December 1939 essay "The ABC of Materialist Dialectics", in
*In Defense of Marxism*, uses a pound of sugar for that distinction: a quantity
can change over time, while a term is still equal to itself. This file does not
quote the essay. `sugarWeight` is a toy function, not a figure from it.
-/

namespace Trotsky.Identity

/-- Equality of a term with itself in a type.

This is not a claim that a physical thing never changes. The pound-of-sugar
example in Trotsky's 1939 "The ABC of Materialist Dialectics" is the prose
version of that distinction: the quantity can change, and each term you write
is still equal to itself. -/
theorem term_eq_self {α : Sort u} (a : α) : a = a := rfl

/-- A moment at which a quantity can be read. -/
abbrev Time := Nat

/-- At one time, a quantity equals itself, whatever the function `w` is. -/
theorem weight_refl (w : Time → Nat) (t1 : Time) : w t1 = w t1 := rfl

/-- Toy stand-in for a changing portion of sugar: one unit at time 0,
two units at every later time. Not a measurement. -/
def sugarWeight : Time → Nat
  | 0 => 1
  | _ => 2

/-- Concrete counterexample: `sugarWeight 0 = sugarWeight 1` is false. -/
theorem sugarWeight_differs : sugarWeight 0 ≠ sugarWeight 1 := by
  decide

/-- So `w t1 = w t2` need not hold. Witness: `sugarWeight` at times 0 and 1. -/
theorem weight_may_differ :
    ∃ (w : Time → Nat) (t1 t2 : Time), w t1 ≠ w t2 :=
  ⟨sugarWeight, 0, 1, sugarWeight_differs⟩

end Trotsky.Identity
