module

import ANNS.ChapterI.StandardCubeCurrentClasses

/-! The normal-form functional is exactly ordinary top-form integration. -/

noncomputable section
open ANNS ANNS.CompactCube ANNS.ExteriorDerivative MeasureTheory

example (η : Tests (Fin 3 → ℝ) ℂ 3 (standardDomain 3)) :
    standardIntegralCLM ℂ 3 η=∫ x : Fin 3 → ℝ,η x (Pi.basisFun ℝ (Fin 3)) :=
  standardIntegralCLM_eq_integral ℂ 3 η

example (z : ℂ) : standardIntegralCLM ℂ 3 (standardTopTest ℂ 3 z)=z :=
  standardIntegral_topTest ℂ 3 z

example (ℓ : StrongDual ℂ (Fin 2 → ℂ)) :
    Coefficients.standardCubeTopEquiv (Fin 2 → ℂ) 3 (standardConstantClass (Fin 2 → ℂ) 3 ℓ)=ℓ :=
  standardCubeTopEquiv_constant (Fin 2 → ℂ) 3 ℓ
