module

public import ANNS.ChapterI.UnorientedSideAtlas
public import ANNS.ChapterI.NormalChartHalves

/-! # I.8.58. A locally flat codimension-one subset has two local sides -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.Hypersurface

variable {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Y : Set X}

/-- Centered ambient charts carrying the given subset onto a hyperplane.
No orientation, parameterization or smoothness of the chart is needed. -/
structure LocalHyperplane (Y : Set X) (F : Type*) [NormedAddCommGroup F] where
  chart : Y → OpenPartialHomeomorph X (ℝ × F)
  mem : ∀ i, i.val ∈ (chart i).source
  center : ∀ i, chart i i.val=0
  zero : ∀ i z, z ∈ (chart i).source → (z ∈ Y ↔ (chart i z).1=0)

namespace LocalHyperplane

variable (A : LocalHyperplane Y F)

def label (i : Y) (z : X) := decide (0 < (A.chart i z).1)

omit [NormedSpace ℝ F] in
theorem chart_side (i : Y) :
    ∀ b,(A.chart i).source ∩ side Y (A.label i) b=
      (A.chart i).source ∩ (A.chart i) ⁻¹' {v | v.1 ∈ half b} := by
  intro b
  ext z
  refine and_congr_right fun hz ↦ ?_
  change _ ↔ (A.chart i z).1 ∈ half b
  rw [half_sign]
  exact and_congr_left' (not_congr (A.zero i z hz))

omit [NormedSpace ℝ F] in
theorem boundary (i : Y) (x : X) (hx : x ∈ Y) (hi : x ∈ (A.chart i).source)
    (b : Bool) : x ∈ closure ((A.chart i).source ∩ side Y (A.label i) b) := by
  rw [A.chart_side]
  let e := A.chart i
  let γ (t : ℝ) := (t,(e x).2)
  have h₀ : γ 0=e x := Prod.ext ((A.zero i _ hi).mp hx).symm rfl
  have hγ : Tendsto γ (𝓝[half b] 0) (𝓝 (e x)) := by
    have hc : Continuous γ := continuous_id'.prodMk continuous_const
    exact (h₀ ▸ hc.tendsto 0 : Tendsto γ (𝓝 0) (𝓝 (e x))).mono_left nhdsWithin_le_nhds
  have hn : NeBot (𝓝[half b] 0) := by cases b <;> unfold half <;> infer_instance
  have hc := (e.continuousAt_symm (e.map_source hi)).tendsto.comp hγ
  rw [e.left_inv hi] at hc
  apply mem_closure_iff_nhds.mpr
  intro s hs
  obtain ⟨t,hb,ht,hm⟩ := ((show ∀ᶠ t in 𝓝[half b] 0,t ∈ half b from self_mem_nhdsWithin).and
    ((hγ.eventually (e.open_target.eventually_mem (e.map_source hi))).and
    (hc.eventually (show ∀ᶠ z in 𝓝 x,z ∈ s from hs)))).exists
  refine ⟨e.symm (γ t),hm,e.map_target ht,?_⟩
  change (e (e.symm (γ t))).1 ∈ half b
  rw [e.right_inv ht]
  exact hb

def atlas (hy : IsClosed Y) : SideAtlas Y := by
  classical
  let U (x : X) := if h : x ∈ Y then (A.chart ⟨x,h⟩).source else Yᶜ
  let f (x : X) := if h : x ∈ Y then A.label ⟨x,h⟩ else fun _ ↦ false
  refine ⟨U,?_,?_,f,?_,?_,?_⟩
  · intro i
    by_cases h : i ∈ Y
    · simpa only [U,dite_eq_left h] using (A.chart ⟨i,h⟩).open_source
    · simpa only [U,dite_eq_right h] using hy.isOpen_compl
  · intro i
    by_cases h : i ∈ Y
    · simpa only [U,dite_eq_left h] using A.mem ⟨i,h⟩
    · simpa only [U,dite_eq_right h] using (show i ∈ Yᶜ from h)
  · intro i b
    by_cases h : i ∈ Y
    · simp only [U,f,dite_eq_left h,A.chart_side]
      exact (A.chart ⟨i,h⟩).isOpen_inter_preimage ((half_open b).preimage continuous_fst)
    · cases b <;> simp [U,f,h,side]
      exact hy.isOpen_compl.inter hy.isOpen_compl
  · intro i x hx hi b
    by_cases h : i ∈ Y
    · simp only [U,f,dite_eq_left h] at hi ⊢
      exact A.boundary _ x hx hi b
    · simp only [U,dite_eq_right h] at hi
      exact False.elim (hi hx)
  · intro x hx s hs
    let i : Y := ⟨x,hx⟩
    obtain ⟨W,wo,wx,wc,ws,hw⟩ := chart_halves (A.chart i) (A.mem i) (A.center i) 1 hs
    refine ⟨W,wo,wx,ws,fun b ↦ ?_⟩
    simp only [f,dite_eq_left hx]
    rw [← inter_eq_self_of_subset_left wc,inter_assoc,A.chart_side,← inter_assoc,
      inter_eq_self_of_subset_left wc]
    change IsPreconnected (W ∩ {z | (A.chart i z).1 ∈ half b})
    simpa only [one_mul] using (hw b).2

end LocalHyperplane

end ANNS.Hypersurface
