module

public import ANNS.ChapterIII.KazamaEquation

/-! # ANNS III.2.200. Compatibility of annular Laurent splittings as the inner radius shrinks -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS
open scoped Topology
open Oka.Grauert.Laurent
variable {u z : ℂ} {θ : ℝ} {n : ℕ}
variable {U V : Opens ℂ}
open Topology
open scoped UniformConvergence
open ANNS.AnnularCauchy
variable {f : ℂ → ℂ} {C r R s : ℝ}

def Punctured (R : ℝ) (f : ℂ → ℂ) := ∀ z : ℂ,z ≠ 0 → ‖z‖ < R → AnalyticAt ℂ f z

theorem on_annulus (hf : Punctured R f) (hr : 0 < r) :
    DifferentiableOn ℂ f (annulus r R) := fun z hz =>
  (hf z (norm_pos_iff.mp (hr.trans hz.1)) hz.2).differentiableAt.differentiableWithinAt

theorem coherent_parts (hf : Punctured R f) (hr : 0 < r) (h : r ≤ s) (w : s < R) :
    EqOn (AnnularCauchy.inner s R f) (AnnularCauchy.inner r R f) (ball 0 R) ∧
      EqOn (outer s R f) (outer r R f) (ball 0 s⁻¹) := by
  have p := hr.trans_le h
  have k := h.trans_lt w
  have g := on_annulus hf hr
  exact SphereDifference.unique_normalization p w (on_annulus hf p)
    (inner_holomorphic hr k g)
    ((outer_holomorphic hr k g).mono (ball_subset_ball ((inv_le_inv₀ p hr).mpr h)))
    (outer_zero _ _ _) (fun _ hz => AnnularCauchy.split hr k g ⟨h.trans_lt hz.1,hz.2⟩)

theorem annulus_level (hR : 0 < R) (z : ℂ) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ z ∈ ball (0:ℂ) r⁻¹ := by
  have j : 0 < ‖z‖ + 1 := by positivity
  obtain ⟨a,p,t⟩ := exists_between (lt_min hR (inv_pos.mpr j))
  obtain ⟨b,c⟩ := lt_min_iff.mp t
  refine ⟨a,p,b,?_⟩
  rw [mem_ball_zero_iff]
  exact (lt_add_one _).trans ((lt_inv_comm₀ j p).mpr c)

def tail (hR : 0 < R) (f : ℂ → ℂ) (z : ℂ) := outer (annulus_level hR z).choose R f z

theorem tail_agrees (hR : 0 < R) (hf : Punctured R f) (hr : 0 < r) (h : r < R) :
    EqOn (tail hR f) (outer r R f) (ball 0 r⁻¹) := by
  intro z hz
  unfold tail
  have ⟨p,t,e⟩ := (annulus_level hR z).choose_spec
  rcases le_total (annulus_level hR z).choose r with w|w
  · exact ((coherent_parts hf p w h).2 hz).symm
  exact (coherent_parts hf hr w t).2 e

theorem tail_entire (hR : 0 < R) (hf : Punctured R f) : Entire (tail hR f) := by
  intro z
  obtain ⟨a,p,t,e⟩ := annulus_level hR z
  apply ((outer_holomorphic p t (on_annulus hf p)).analyticOnNhd isOpen_ball z e).congr
  exact (tail_agrees hR hf p t).symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds e)

theorem tail_zero (hR : 0 < R) (f : ℂ → ℂ) : tail hR f 0 = 0 :=
  outer_zero _ _ _

end ANNS.ChapterIII.Kazama
