import Physlib.Particles.StandardModel.AnomalyCancellation.NoGrav.One.Lemmas
open SM SMCharges SMACCs
set_option backward.isDefEq.respectTransparency false

theorem e2e1_D01_lit (S : (SMNoGrav 1).Charges) (q l u d x : ℚ) (hq : q = Q S (0 : Fin 1)) (hl : l = L S (0 : Fin 1)) (hu : u = U S (0 : Fin 1)) (hd : d = D S (0 : Fin 1)) (hx : x = E S (0 : Fin 1)) : (accSU3 S = 0 ∧ accSU2 S = 0) ↔ (2*q - u - d = 0 ∧ 3*q + l = 0) := by
  subst hq hl hu hd hx
  have hSU3 : accSU3 S = 2 * Q S (0:Fin 1) + U S (0:Fin 1) + D S (0:Fin 1) := by
    first
      | (simp only [accSU3, LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue, Fin.zero_eta, SMCharges.toSpecies_apply_eq, sum_SMSpecies_numberCharges_one] <;> ring)
      | (simp [accSU3, SMCharges.toSpecies_apply_eq, sum_SMSpecies_numberCharges_one] <;> ring)
      | (rfl)
  have hSU2 : accSU2 S = 3 * Q S (0:Fin 1) + L S (0:Fin 1) := by
    first
      | (simp only [accSU2, LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue, Fin.zero_eta, SMCharges.toSpecies_apply_eq, sum_SMSpecies_numberCharges_one] <;> ring)
      | (simp [accSU2, SMCharges.toSpecies_apply_eq, sum_SMSpecies_numberCharges_one] <;> ring)
      | (rfl)
  rw [hSU3, hSU2]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

#print axioms e2e1_D01_lit
