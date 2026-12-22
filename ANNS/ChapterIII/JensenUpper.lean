module

public import ANNS.ChapterIII.JensenCircle

/-! # ANNS III.2.85. Upper semicontinuity of monotone compositions and common lower truncations. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Jensen

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : Set E} {f : E → WithBot ℝ} {a v : E} {r : ℝ}
  {ι : Type} [Fintype ι] {χ : (ι → ℝ) → ℝ} {F : ι → E → WithBot ℝ}

theorem upper {X : Type} [TopologicalSpace X] {W : Set X} {g : ι → X → ℝ}
    (hg : ∀ i,UpperSemicontinuousOn (g i) W)
    (hc : Continuous χ) (hm : Monotone χ) :
    UpperSemicontinuousOn (fun y ↦ χ (fun i ↦ g i y)) W := by
  intro x hx b hb
  have hh : Continuous (fun t : ℝ ↦ χ (fun i ↦ g i x + t)) :=
    hc.comp (continuous_pi (fun i ↦ continuous_const.add continuous_id))
  have hl : ∀ᶠ t in 𝓝[>] (0:ℝ), χ (fun i ↦ g i x + t) < b :=
    ((hh.continuousAt (x := 0)).eventually (gt_mem_nhds (by simpa using hb))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨δ,hδ,he⟩ := (eventually_mem_nhdsWithin.and hl).exists
  have h : ∀ᶠ y in 𝓝[W] x, ∀ i,g i y < g i x + δ :=
    eventually_all.mpr fun i ↦ hg i x hx _ (lt_add_of_pos_right _ hδ)
  filter_upwards [h] with y hy using (hm (fun i ↦ (hy i).le)).trans_lt he

def trunc (χ : (ι → ℝ) → ℝ) (F : ι → E → WithBot ℝ) (b : ℝ) (y : E) :=
  χ (fun i ↦ cut b (F i) y)

theorem trunc_upper (hf : ∀ i,Psh U (F i)) (hc : ConvexOn ℝ univ χ)
    (hm : Monotone χ) (b : ℝ) :
    UpperSemicontinuousOn (trunc χ F b) U :=
  upper (fun i ↦ upper_cut (hf i).upper b)
    (continuousOn_univ.mp (hc.continuousOn isOpen_univ)) hm

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι] in
theorem floor (hm : Monotone χ) (F : ι → E → WithBot ℝ) (b : ℝ) (a : E) :
    χ (fun _ ↦ b) ≤ trunc χ F b a :=
  hm fun i ↦ (cut_order b (F i) a).1

theorem integrable_circle {s : ℝ} {g : ℂ → ℝ} {D : Set ℂ}
    (hg : UpperSemicontinuousOn g D) (hb : ∀ z,s ≤ g z)
    (hr : 0 < r) (hs : sphere 0 r ⊆ D) : CircleIntegrable g 0 r := by
  have he : clip s (Plane.ofReal g) = g :=
    funext fun z ↦ (clip_coe (a := g z) rfl).trans (max_eq_right (hb z))
  exact he ▸ clip_integrable (Plane.upper_iff.mpr hg) hr.le hs s

end ANNS.ChapterIII.Plurisubharmonic.Jensen
