import Mathlib

namespace LohitsiriTong

theorem sum_even (q u d : ℤ) (h : 2*q - u - d = 0) : Even (u+d) := by
  exact ⟨q, by omega⟩

theorem half_difference (u d : ℤ) (h : Even (u+d)) : ∃ y : ℤ, u-d = 2*y := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k-d, by omega⟩

theorem lepton_charge (q l : ℤ) (h : 3*q + l = 0) : l = -3*q := by omega

theorem substitute_cubic (q l u d x y : ℤ)
    (hSum : 2*q - u - d = 0) (hDiff : u-d = 2*y)
    (hLepton : l = -3*q)
    (hCubic : 6*q^3 + 2*l^3 - 3*u^3 - 3*d^3 - x^3 = 0) :
    x^3 + 18*q*y^2 + 54*q^3 = 0 := by
  have hu : u = q+y := by omega
  have hd : d = q-y := by omega
  rw [hu, hd, hLepton] at hCubic
  linear_combination -hCubic

theorem eq6 (q l u d x : ℤ) (hSum : 2*q - u - d = 0)
    (hLinear : 3*q + l = 0)
    (hCubic : 6*q^3 + 2*l^3 - 3*u^3 - 3*d^3 - x^3 = 0) :
    ∃ y : ℤ, u-d = 2*y ∧ x^3 + 18*q*y^2 + 54*q^3 = 0 := by
  obtain ⟨y, hDiff⟩ := half_difference u d (sum_even q u d hSum)
  exact ⟨y, hDiff, substitute_cubic q l u d x y hSum hDiff
    (lepton_charge q l hLinear) hCubic⟩

end LohitsiriTong

#print axioms LohitsiriTong.sum_even
#print axioms LohitsiriTong.half_difference
#print axioms LohitsiriTong.lepton_charge
#print axioms LohitsiriTong.substitute_cubic
#print axioms LohitsiriTong.eq6
