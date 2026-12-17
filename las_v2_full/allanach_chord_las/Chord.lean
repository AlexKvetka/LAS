import Mathlib

namespace Allanach

def cubic (x y z : ℚ) : ℚ := x^3 + y^3 + z^3 - (x+y+z)^3

theorem chord_factorization (k₁ k₂ l a b : ℚ) :
    cubic (a*k₁) (a*k₂+b*l) (-a*k₁-b*l) =
      -3*(k₁-k₂)*l*a*b*((k₁+k₂)*a+l*b) := by
  unfold cubic
  ring

theorem chord_point (k₁ k₂ l : ℚ) (hl : l ≠ 0) :
    (l, -(k₁+k₂)) ≠ (0, 0) ∧
    cubic (l*k₁) (l*k₂-(k₁+k₂)*l) (-l*k₁+(k₁+k₂)*l) = 0 := by
  constructor
  · intro h
    exact hl (congrArg Prod.fst h)
  · convert chord_factorization k₁ k₂ l l (-(k₁+k₂)) using 1 <;> ring

end Allanach

#print axioms Allanach.chord_factorization
#print axioms Allanach.chord_point
