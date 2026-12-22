module

public import ANNS.ChapterIII.SerreScalarStage

/-! # ANNS III.2.132. The local action is continuous after a cut with compact support -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 7900
set_option synthInstance.maxHeartbeats 310000
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set Function
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open scoped Topology Manifold ContDiff Classical CousinData.Vector Bundle
open Atlas Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
variable {P : Presentation A V r} (C : FormTopology.Cover P)
open Hodge Hodge.DisplayProbe Hodge.DisplayProbe.LaplaceChart FormTopology LocalDolbeault
open Bidegree Bidegree.WithFrame Positivity TensorProduct
open scoped TensorProduct Pointwise
variable [T2Space X] (L : CompactExhaustion X) {p q : ℕ}
    (a : P.Inside ⊤)
open Plurisubharmonic.PotentialCurrent AnalyticGeometry.Integration.Restriction
open Bidegree.Frame

variable (F : C.Global p q →ₗ[ℂ] carried C L p q a.val.base)
    (K : Compacts X) (hK : (K : Set X) ⊆ a.val.base)
    (hs : ∀ v, C.into p q L (F v).val ∈ C.fixed p q K)
    (hc : Continuous (fun v => C.into p q L (F v).val))

include hK hs hc in
theorem component_coeff_continuous (i : Fin r) (J : Index p a.val.dim) (H' : Index q a.val.dim) :
    Continuous (fun v => readCoeff J H' (component C L a p q i (F v))) := by
  let M : Compacts (H a.val.dim) := ⟨_,image_compact K.isCompact hK⟩
  apply continuous_test_of_values ((readCoeff J H').comp ((component C L a p q i).comp F))
    M (image_sub hK)
  · intro v
    obtain ⟨φ,e,t⟩ := coefficient_test C L a K hK (v := (F v).val) (hs v) i J H'
    have he : readCoeff J H' (component C L a p q i (F v)) = φ := by
      apply Bidegree.test_ext
      intro z _
      change (includeTest a.val.domain _).val z = (includeTest a.val.domain φ).val z
      rw [read_include,component_column,e]
    simp only [LinearMap.comp_apply,he]
    exact t
  intro z hz
  let d := (exteriorBasis a.val.dim).coord (Bidegree.code J H')
  have hy := a.val.from_domain hz
  refine Continuous.congr ((C.point_continuous p q a.val hy i d).comp hc) ?_
  intro v
  change d (atLF C L p q a.val (a.val.e.symm z) i (F v).val) =
    readCoeff J H' (component C L a p q i (F v)) z
  rw [test_eval_coeff,← component_at C L a (F v) i hy,a.val.e.right_inv hz.1]

include hK hs hc in
theorem component_action_continuous (i : Fin r) (R : Currents a.val.domain) :
    Continuous (fun v => action a.val.domain R (component C L a p q i (F v))) :=
  action_of_coefficients R (fun v => component_type C L a (F v) i)
    (component_coeff_continuous C L a F K hK hs hc i)

end ANNS.ChapterIII.SupportDuality
