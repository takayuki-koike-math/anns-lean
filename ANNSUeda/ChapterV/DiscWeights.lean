module

public import ANNSUeda.ChapterV.LogDisc
public import ANNS.ChapterIII.PshSliceAlgebra

/-! # ANNS V.4.4–5. Plurisubharmonic weights in arbitrary complex charts, with singular values. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}


namespace DiscWeights
open ANNS.OneVariable ANNS.ChapterIII.Plurisubharmonic Real Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X]
  {U V : Set X} {f g : X → WithBot ℝ} {x : X}
local notation "Iₑ" => 𝓘(ℂ,E)

/-- Local weights tested on all holomorphic discs. -/
structure On (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] (U : Set X) (f : X → WithBot ℝ) : Prop where
  upper : UpperSemicontinuousOn f U
  disc : ∀ (D : Set ℂ),IsOpen D → ∀ d : ℂ → X,
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ,E) ∞ d D → MapsTo d D U →
    SubharmonicOn (f ∘ d) D

theorem On.mono (hf : On E U f) (h : V ⊆ U) : On E V f :=
  ⟨hf.upper.mono h,fun D ho d hd hm => hf.disc D ho d hd (hm.mono_right h)⟩

theorem On.add (hf : On E U f) (hg : On E U g) : On E U (f+g) :=
  ⟨upper_add hf.upper hg.upper,fun D ho d hd hm =>
    Slice.sum ho (hf.disc D ho d hd hm) (hg.disc D ho d hd hm)⟩

theorem On.sup (hf : On E U f) (hg : On E U g) : On E U (f ⊔ g) :=
  ⟨hf.upper.sup hg.upper,fun D ho d hd hm =>
    Slice.max_pair ho (hf.disc D ho d hd hm) (hg.disc D ho d hd hm)⟩

theorem On.local_of_eq (h : ∀ x ∈ U,∃ (V : Set X) (g : X → WithBot ℝ),
    IsOpen V ∧ x ∈ V ∧ On E V g ∧ EqOn f g V) : On E U f := by
  have hu : UpperSemicontinuousOn f U := by
    intro x hx t ht
    obtain ⟨V,g,ho,hv,hg,he⟩ := h x hx
    have hh := hg.upper x hv t ((he hv).symm.trans_lt ht)
    rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds hv)] at hh
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds,
      (ho.eventually_mem hv).filter_mono nhdsWithin_le_nhds] with y hy hm
    exact (he hm).trans_lt hy
  refine ⟨hu,?_⟩
  intro D hD d hd hm
  refine ⟨hu.comp hd.continuousOn hm,?_⟩
  intro z hz
  obtain ⟨V,g,ho,hv,hg,he⟩ := h _ (hm hz)
  have ho' := hd.continuousOn.isOpen_inter_preimage hD ho
  have hz' : z ∈ D ∩ d ⁻¹' V := ⟨hz,hv⟩
  have hs := hg.disc _ ho' d (hd.mono inter_subset_left) (fun _ hy => hy.2)
  filter_upwards [small_discs (ho'.mem_nhds hz'),hs.mean z hz'] with r hr hmean
  intro b
  have ht : EqOn (clip b (f ∘ d)) (clip b (g ∘ d)) (sphere z |r|) := by
    rw [abs_of_pos hr.1]
    intro y hy
    have hy' := (hr.2 (sphere_subset_closedBall hy)).2
    simp only [clip,Function.comp_apply,he hy']
  rw [Function.comp_apply,he hv,circleAverage_congr_sphere ht]
  exact hmean b

end DiscWeights

end
end ANNS.ChapterV
