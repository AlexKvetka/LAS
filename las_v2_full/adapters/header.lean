import Physlib.Particles.StandardModel.AnomalyCancellation.NoGrav.One.Lemmas
open SM SMCharges SMACCs
set_option backward.isDefEq.respectTransparency false

namespace PaperNG
noncomputable def q (S : (SMNoGrav 1).Charges) : ℚ := Q S (0 : Fin 1)
noncomputable def l (S : (SMNoGrav 1).Charges) : ℚ := L S (0 : Fin 1)
noncomputable def u (S : (SMNoGrav 1).Charges) : ℚ := -(U S (0 : Fin 1))
noncomputable def d (S : (SMNoGrav 1).Charges) : ℚ := -(D S (0 : Fin 1))
noncomputable def x (S : (SMNoGrav 1).Charges) : ℚ := -(E S (0 : Fin 1))
end PaperNG

namespace PaperSM
noncomputable def q (S : (SMCharges 1).Charges) : ℚ := Q S (0 : Fin 1)
noncomputable def l (S : (SMCharges 1).Charges) : ℚ := L S (0 : Fin 1)
noncomputable def u (S : (SMCharges 1).Charges) : ℚ := -(U S (0 : Fin 1))
noncomputable def d (S : (SMCharges 1).Charges) : ℚ := -(D S (0 : Fin 1))
noncomputable def x (S : (SMCharges 1).Charges) : ℚ := -(E S (0 : Fin 1))
end PaperSM
