module

public import ANNS.ChapterI.OpenContractionCohomology
public import ANNS.ChapterI.SmoothHomotopy
public import Mathlib.Topology.Homotopy.Contractible

/-! # I.8.43: de Rham cohomology of a topologically contractible open set

No smooth contraction is supplied as an extra hypothesis. The contraction
from mathlib's ContractibleSpace is smoothed by the already proved relative
Whitney theorem, with both endpoints fixed. Its actual integrated pullback
then gives a primitive of every closed positive-degree form.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function TopologicalSpace
open scoped ContDiff Topology Manifold

namespace ANNS.OpenEuclideanForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (U : Opens E) [ContractibleSpace U]

theorem exists_smooth_contraction :
    ∃ (H : OpenHomotopy U U) (a : E),a ∈ U ∧
      EqOn (fun x ↦ H.map (0,x)) (fun _ ↦ a) U ∧ EqOn (fun x ↦ H.map (1,x)) id U := by
  let : LocallyCompactSpace U := ChartedSpace.locallyCompactSpace E U
  obtain ⟨a,⟨h⟩⟩ := id_nullhomotopic U
  obtain ⟨K,hK,hK0,hK1⟩ := SmoothHomotopy.exists_smooth_openTarget (E := E) U a
    (f := ContinuousMap.const U a) (g := ContinuousMap.id U)
    contMDiff_const contMDiff_id h.symm
  obtain ⟨r,hr,hri⟩ := SmoothHomotopy.exists_open_projection U a
  let Ω : Opens (ℝ × E) := ⟨univ ×ˢ (U : Set E),isOpen_univ.prod U.isOpen⟩
  let f : ℝ × E → E := fun z ↦ (K (z.1,r z.2)).val
  have hR : ContMDiffOn 𝓘(ℝ,ℝ × E) 𝓘(ℝ,E) ∞ (fun z : ℝ × E ↦ r z.2) Ω :=
    hr.comp (contDiffOn_snd.contMDiffOn) (fun _ hz ↦ hz.2)
  have hpair : ContMDiffOn 𝓘(ℝ,ℝ × E) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) ∞
      (fun z : ℝ × E ↦ (z.1,r z.2)) Ω := contDiffOn_fst.contMDiffOn.prodMk hR
  have hf : ContDiffOn ℝ ∞ f Ω :=
    (contMDiff_subtypeVal.comp_contMDiffOn (hK.comp_contMDiffOn hpair)).contDiffOn
  let H : OpenHomotopy U U :=
    ⟨Ω,f,hf,fun z _ ↦ (K (z.1,r z.2)).property,fun _ hz ↦ ⟨mem_univ _,hz.2⟩⟩
  refine ⟨H,a.val,a.property,?_,?_⟩
  · intro x _
    exact congrArg Subtype.val (hK0 (r x))
  · intro x hx
    change (K (1,r x)).val=x
    rw [hK1]
    exact congrArg Subtype.val (hri ⟨x,hx⟩)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] {p : ℕ}

theorem contractible_positive_cohomology : Subsingleton (PositiveCohomology (F := F) U p) := by
  obtain ⟨H,a,ha,h0,h1⟩ := exists_smooth_contraction U
  exact H.contraction_cohomology_subsingleton a ha h0 h1

theorem contractible_primitive (η : Space (F := F) U (p+1)) (hc : d U η=0) :
    ∃ β : Space (F := F) U p,d U β=η := by
  obtain ⟨H,a,ha,h0,h1⟩ := exists_smooth_contraction U
  exact ⟨H.primitive η,H.contraction_primitive a ha h0 h1 η hc⟩

omit [CompleteSpace F] in
def contractible_zero_equiv (a : U) : ZeroCohomology (F := F) U ≃ₗ[ℂ] F :=
  zeroEquiv U (isPreconnected_iff_preconnectedSpace.mpr inferInstance) a.val a.property

end ANNS.OpenEuclideanForms
