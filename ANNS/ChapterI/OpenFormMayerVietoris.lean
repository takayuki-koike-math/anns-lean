module

public import ANNS.ChapterI.OpenFormRestrictions
public import ANNS.ChapterI.SmoothHomotopy
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Ordinary Mayer-Vietoris short exactness on open Euclidean domains

A subordinate smooth partition on the union is constructed by mathlib.
Its relative support proves smooth extension of the weighted overlap forms,
so the difference of restrictions is surjective in every degree.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function TopologicalSpace
open scoped ContDiff Topology Manifold

namespace ANNS.OpenFormRestriction
open OpenEuclideanForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (U V : Opens E)

theorem two_partition :
    ∃ ρ σ : E → ℝ,ContDiffOn ℝ ∞ ρ (U ⊔ V) ∧ ContDiffOn ℝ ∞ σ (U ⊔ V) ∧
      (∀ x ∈ U ⊔ V,ρ x+σ x=1) ∧
      (∀ x ∈ U ⊔ V,x ∉ U → ρ=ᶠ[𝓝 x] 0) ∧
      (∀ x ∈ U ⊔ V,x ∉ V → σ=ᶠ[𝓝 x] 0) := by
  classical
  by_cases hn : ((U ⊔ V : Opens E) : Set E).Nonempty
  · obtain ⟨a,ha⟩ := hn
    let W : Opens E := U ⊔ V
    let : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace E W
    obtain ⟨r,hr,hri⟩ := SmoothHomotopy.exists_open_projection W ⟨a,ha⟩
    let O : Bool → Set W := fun b ↦ Subtype.val ⁻¹' (if b then (U : Set E) else V)
    have ho : ∀ b,IsOpen (O b) := by
      intro b
      cases b
      · exact V.isOpen.preimage continuous_subtypeVal
      · exact U.isOpen.preimage continuous_subtypeVal
    have hc : (univ : Set W) ⊆ ⋃ b,O b := by
      intro x _
      rcases x.property with hx | hx
      · exact mem_iUnion.mpr ⟨true,hx⟩
      · exact mem_iUnion.mpr ⟨false,hx⟩
    obtain ⟨P,hP⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E) isClosed_univ O ho hc
    refine ⟨fun x ↦ P true (r x),fun x ↦ P false (r x),
      ((P true).contMDiff.comp_contMDiffOn hr).contDiffOn,
      ((P false).contMDiff.comp_contMDiffOn hr).contDiffOn,?_,?_,?_⟩
    · intro x _
      simpa [add_comm] using P.sum_finsupport' (r x) (mem_univ _) (Finset.subset_univ _)
    · intro x hx hxU
      have hz : r x ∉ tsupport (P true) := by
        intro hs
        have h := hP true hs
        rw [hri ⟨x,hx⟩] at h
        exact hxU h
      have hrx : ContinuousAt r x :=
        (hr x hx).continuousWithinAt.continuousAt (W.isOpen.mem_nhds hx)
      exact (notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto hrx
    · intro x hx hxV
      have hz : r x ∉ tsupport (P false) := by
        intro hs
        have h := hP false hs
        rw [hri ⟨x,hx⟩] at h
        exact hxV h
      have hrx : ContinuousAt r x :=
        (hr x hx).continuousWithinAt.continuousAt (W.isOpen.mem_nhds hx)
      exact (notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto hrx
  · refine ⟨0,0,contDiffOn_const,contDiffOn_const,?_,?_,?_⟩ <;>
      intro x hx <;> exact (hn ⟨x,hx⟩).elim

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [FiniteDimensional ℝ E] in
theorem smooth_weighted (η : E → G) (hη : ContDiffOn ℝ ∞ η (U ⊓ V))
    (ρ : E → ℝ) (hρ : ContDiffOn ℝ ∞ ρ (U ⊔ V))
    (hzero : ∀ x ∈ U,x ∉ V → ρ=ᶠ[𝓝 x] 0) :
    ContDiffOn ℝ ∞ (fun x ↦ ρ x • η x) U := by
  intro x hx
  by_cases hxV : x ∈ V
  · exact (((hρ x (Or.inl hx)).contDiffAt ((U ⊔ V).isOpen.mem_nhds (Or.inl hx))).smul
      ((hη x ⟨hx,hxV⟩).contDiffAt ((U ⊓ V).isOpen.mem_nhds ⟨hx,hxV⟩))).contDiffWithinAt
  · have he : (fun y ↦ ρ y • η y)=ᶠ[𝓝 x] (fun _ ↦ (0 : G)) := by
      filter_upwards [hzero x hx hxV] with y hy
      simp only [Pi.zero_apply] at hy
      rw [hy,zero_smul]
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

theorem difference_surjective (p : ℕ) : Surjective (difference (F := F) U V p) := by
  intro η
  obtain ⟨ρ,σ,hρ,hσ,h1,hρ0,hσ0⟩ := two_partition U V
  let a : Space (F := F) U p := pack U (fun x ↦ σ x • η x)
    (smooth_weighted U V η (smooth (U ⊓ V) η) σ hσ (fun x hx ↦ hσ0 x (Or.inl hx)))
  have hηV : ContDiffOn ℝ ∞ (η : E → _) (V ⊓ U) :=
    (smooth (U ⊓ V) η).mono (fun _ hx ↦ ⟨hx.2,hx.1⟩)
  have hρV : ContDiffOn ℝ ∞ ρ (V ⊔ U) := by simpa only [sup_comm] using hρ
  let b : Space (F := F) V p := pack V (fun x ↦ ρ x • η x)
    (smooth_weighted V U η hηV ρ hρV (fun x hx ↦ hρ0 x (Or.inr hx)))
  refine ⟨(a,-b),?_⟩
  apply ext_of_eqOn (U ⊓ V)
  intro x hx
  rw [difference_apply U V _ hx]
  change a x- -(b x)=η x
  rw [show a x=σ x • η x from pack_apply_mem U _ _ hx.1,
    show b x=ρ x • η x from pack_apply_mem V _ _ hx.2,
    sub_neg_eq_add,← add_smul,add_comm (σ x),h1 x (Or.inl hx.1),one_smul]

theorem mayer_vietoris_short_exact (p : ℕ) :
    Injective (diagonal (F := F) U V p) ∧
      (diagonal (F := F) U V p).range=(difference (F := F) U V p).ker ∧
      Surjective (difference (F := F) U V p) :=
  ⟨diagonal_injective U V p,range_diagonal U V p,difference_surjective U V p⟩

end ANNS.OpenFormRestriction
