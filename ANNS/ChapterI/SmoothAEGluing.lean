module

public import ANNS.ChapterI.AEGluing
public import ANNS.ChapterI.SobolevSmoothRepresentatives
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Gluing smooth representatives of a local a.e. class

Local continuous representatives agree pointwise on open overlaps because
volume has full support. A countable subcover then proves a.e. agreement of
the resulting smooth function with the original class on the whole domain.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter MeasureTheory Topology
open scoped ContDiff

namespace ANNS.SmoothAEGluing

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_smooth_of_countable_cover {ι : Type*} [Countable ι]
    {Ω : Set E} {f : E → F} (U : ι → Set E) (hU : ∀ i,IsOpen (U i))
    (hcover : Ω ⊆ ⋃ i,U i) (g : ι → E → F) (hg : ∀ i,ContDiff ℝ ∞ (g i))
    (he : ∀ i,g i=ᵐ[volume.restrict (U i)] f) :
    ∃ v : E → F,ContDiffOn ℝ ∞ v Ω ∧ v=ᵐ[volume.restrict Ω] f := by
  classical
  have hae (i j : ι) : g i=ᵐ[volume.restrict (U i ∩ U j)] g j := by
    have hi : g i=ᵐ[volume.restrict (U i ∩ U j)] f :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (he i)
    have hj : g j=ᵐ[volume.restrict (U i ∩ U j)] f :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (he j)
    exact hi.trans hj.symm
  have hc (i j : ι) : EqOn (g i) (g j) (U i ∩ U j) :=
    Measure.eqOn_open_of_ae_eq (hae i j) ((hU i).inter (hU j))
      (hg i).continuous.continuousOn (hg j).continuous.continuousOn
  let v := AEGluing.representative U g
  have hv (i : ι) : EqOn v (g i) (U i) := by
    intro x hx
    have hex : ∃ j,x ∈ U j := ⟨i,hx⟩
    change AEGluing.representative U g x=g i x
    rw [AEGluing.representative,dite_eq_left hex]
    exact hc hex.choose i ⟨hex.choose_spec,hx⟩
  refine ⟨v,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hx)
    have hvn : v=ᶠ[𝓝 x] g i :=
      Filter.mem_of_superset ((hU i).mem_nhds hi) (fun y hy ↦ hv i hy)
    exact ((hg i).contDiffAt.congr_of_eventuallyEq hvn).contDiffWithinAt
  · apply ae_restrict_of_ae_restrict_of_subset hcover
    exact AEGluing.ae_eq_of_cover volume U (fun i ↦
      (AEGluing.representative_eq_ae volume U (fun j ↦ (hU j).measurableSet) g hae i).trans (he i))

theorem exists_smooth_of_local {Ω : Set E} {f : E → F}
    (hlocal : ∀ x ∈ Ω,∃ U : Set E,IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧
      ∃ g : E → F,ContDiff ℝ ∞ g ∧ g=ᵐ[volume.restrict U] f) :
    ∃ v : E → F,ContDiffOn ℝ ∞ v Ω ∧ v=ᵐ[volume.restrict Ω] f := by
  classical
  have h0 (x : Ω) := hlocal x x.property
  choose U hU hx hsub g hg he using h0
  have hcover : Ω ⊆ ⋃ i : Ω,U i := by
    intro x hxΩ
    exact mem_iUnion.mpr ⟨⟨x,hxΩ⟩,hx ⟨x,hxΩ⟩⟩
  obtain ⟨I,hI,hcoverI⟩ := (HereditarilyLindelofSpace.isLindelof Ω).elim_countable_subcover U hU hcover
  let : Countable I := hI.to_subtype
  have hcover' : Ω ⊆ ⋃ i : I,U i.val := by
    intro x hxΩ
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcoverI hxΩ)
    obtain ⟨hiI,hxi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,hiI⟩,hxi⟩
  exact exists_smooth_of_countable_cover (fun i : I ↦ U i.val) (fun i ↦ hU i.val)
    hcover' (fun i ↦ g i.val) (fun i ↦ hg i.val) (fun i ↦ he i.val)

end ANNS.SmoothAEGluing
