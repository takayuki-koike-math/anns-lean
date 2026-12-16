module

public import ANNS.ChapterII.FlatTransportForms
public import ANNS.ChapterII.LocalDRCoefficient

/-! # ANNS II.3.65, II.3.73, II.3.83. Transition maps on all local flat sections and the cocycle law. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Change

open FunctionRegularity SheafModules BundleConnection.Primal FlatMaps
open Filter Topology
open scoped ContDiff Manifold
variable {J L B : Type} {M : TopCat.{0}} [Group B] [TopologicalSpace B]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L M B}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (P : Along c d id) (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (d.NativeFiber (F := Fin r → ℂ) hd))

variable {U : Opens M} {q : ℕ}

theorem linear_identity (a : Open.Space A U q) :
    linear (identity hc) hc hc A A U q a = a := by
  apply Open.ext A
  intro x _
  apply ContinuousAlternatingMap.ext
  intro v
  rw [linear_eval]
  exact one_smul B (show Fin r → ℂ from a.val x v)

variable [T2Space M] [SigmaCompactSpace M]

abbrev coefficient : flatSheaf c hc A ⟶ flatSheaf d hd D :=
  (morphism P hc hd A D).onKernel

theorem coefficient_value (s : Sec (Coeff M) (flatSheaf c hc A) U) :
    (forms d hd D).value (U := U) ((coefficient P hc hd A D).val.app (op U) s) =
      linear P hc hd A D U 0 ((forms c hc A).value s) :=
  (morphism P hc hd A D).onKernel_value s

theorem coefficient_identity :
    coefficient (identity hc) hc hc A A = 𝟙 (flatSheaf c hc A) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro T
  apply ConcreteCategory.hom_ext
  intro s
  exact (forms c hc A).value_injective T.unop
    ((coefficient_value (identity hc) hc hc A A (U := T.unop) s).trans
      (linear_identity hc A _))

variable {R : Type} {e : CousinData.Cocycle R M B} (Q : Along d e id)
    (he : e.IsFlat)
    (F : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (e.NativeFiber (F := Fin r → ℂ) he))

omit [T2Space M] [SigmaCompactSpace M] in
theorem linear_comp (a : Open.Space A U q) :
    linear Q hd he D F U q (linear P hc hd A D U q a) =
      linear (P.comp Q continuous_id) hc he A F U q a := by
  apply Open.ext F
  intro x _
  apply ContinuousAlternatingMap.ext
  intro v
  rw [linear_eval,linear_eval,linear_eval]
  exact (mul_smul (Q.val x) (P.val x) (show Fin r → ℂ from a.val x v)).symm

theorem coefficient_comp :
    coefficient P hc hd A D ≫ coefficient Q hd he D F =
      coefficient (P.comp Q continuous_id) hc he A F := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro T
  apply ConcreteCategory.hom_ext
  intro s
  apply (forms e he F).value_injective T.unop
  change (forms e he F).value (U := T.unop)
    ((coefficient Q hd he D F).val.app T ((coefficient P hc hd A D).val.app T s)) = _
  rw [coefficient_value,coefficient_value,coefficient_value,linear_comp]

def coefficientIso : flatSheaf c hc A ≅ flatSheaf d hd D where
  hom := coefficient P hc hd A D
  inv := coefficient (backward P) hd hc D A
  hom_inv_id := by rw [coefficient_comp,comp_backward P hc,coefficient_identity]
  inv_hom_id := by rw [coefficient_comp,backward_comp P hd,coefficient_identity]

end ANNS.ChapterII.LocalDeRham.Change
