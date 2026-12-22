module

public import ANNS.ChapterIII.SerreSlotReconstruction
public import ANNS.ChapterIII.DolbeaultProbeExpansion
public import ANNS.ChapterIII.DolbeaultTopologicalGroups

/-! # ANNS III.2.132. The scalar test insertion into the strict LF topology. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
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
    (a : P.Inside ⊤) (s : Slot a.val.dim r p q)

theorem probe_in_fixed (φ : Bidegree.Test a.val.domain)
    (K : Compacts X) (h : a.val.e.symm '' tsupport φ ⊆ (K : Set X)) :
    probe C a s φ ∈ C.fixed p q K := by
  apply (C.fixed_iff p q K _).mpr
  intro c y hy hn i
  rw [read_probe C a s φ c hy]
  by_cases ya : y ∈ a.val.base
  · have he : a.val.e y ∉ tsupport φ := fun t =>
      hn (h ⟨_,t,a.val.e.left_inv (a.val.source ya)⟩)
    rw [image_eq_zero_of_notMem_tsupport he,zero_smul]
  rw [frameValue,ite_eq_right ya,smul_zero]

def probeToLF : Bidegree.Test a.val.domain →ₗ[ℂ] C.LF p q L :=
  (probe C a s).toLinearMap.codRestrict (C.compact p q) fun φ =>
    ⟨⟨_,carrier_compact a φ.hasCompactSupport φ.tsupport_subset⟩,
      probe_in_fixed C a s φ _ (Subset.refl _)⟩

theorem continuous_lf_of_carried {T : Type} [TopologicalSpace T]
    (f : T → C.LF p q L) (h : Continuous ((C.into p q L) ∘ f))
    {K : Set X} (hk : IsCompact K)
    (m : ∀ x, (C.into p q L) (f x) ∈ C.fixed p q ⟨K,hk⟩) :
    Continuous f := by
  obtain ⟨j,hj⟩ := L.exists_superset_of_isCompact hk
  let a : T → C.Stage p q L j := fun x =>
    ⟨(C.into p q L) (f x),C.fixed_mono p q _ _ hj (m x)⟩
  have ca : Continuous a := h.subtype_mk _
  exact (C.insertStage p q L j).continuous.comp ca

theorem continuous_probeToLF : Continuous (probeToLF C L a s) := by
  apply (TestFunction.continuous_iff_continuous_comp _).mpr
  intro K hK
  refine continuous_lf_of_carried C L _ ?_ (carrier_compact a K.isCompact hK) ?_
  · exact (probe C a s).continuous.comp
      (TestFunction.ofSupportedInCLM ℂ hK (F := ℂ) (n := ⊤)).continuous
  intro f
  exact probe_in_fixed C a s _ _ (image_mono f.tsupport_subset)

def probeLF : Bidegree.Test a.val.domain →L[ℂ] C.LF p q L :=
  ⟨probeToLF C L a s,continuous_probeToLF C L a s⟩

theorem into_probeLF (φ : Bidegree.Test a.val.domain) :
    C.into p q L (probeLF C L a s φ) = probe C a s φ := rfl

end ANNS.ChapterIII.SupportDuality

