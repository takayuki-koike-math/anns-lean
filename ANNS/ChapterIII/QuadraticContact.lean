module

public import ANNS.ChapterIII.BoundaryDepth

/-! # ANNS §2.10. A holomorphic germ with quadratic clearance and inward deformations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Boundary

open ANNS.ChapterII ANNS.ChapterII.Ringed Coherence Set
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Exhaustion ComplexTangent Plurisubharmonic
open scoped ContDiff Topology
variable {n : ℕ} {Ω : Opens (H n)} {v : H n → ℝ}
variable {M : SheafOfModules.{0} (holomorphicSheaf Ω)}
open Metric Filter Real Comparison
variable {z w : ℂ} {g : ℂ → ℂ} {r ε : ℝ} {x p : H n}
variable {F L D : ℂ → H n}

/-- The perturbed discs live on a single neighbourhood of z.
    At parameter zero the centre is the only possible point outside Ω. -/
structure Contact (Ω : Opens (H n)) (z : ℂ) (F : ℂ → H n) : Prop where
  hit : F z ∉ Ω
  analytic : AnalyticAt ℂ F z
  gap : ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 z, ball (F y) (c * ‖y-z‖^2) ⊆ Ω
  inward : ∃ (D : ℂ → H n) (r : ℝ), AnalyticAt ℂ D z ∧ 0 < r ∧
    ∀ᶠ y in 𝓝 z, ∀ s ∈ Ioo 0 r, F y + (s:ℂ) • D y ∈ Ω

def NoContact (Ω : Opens (H n)) : Prop := ∀ ⦃z F⦄, ¬Contact Ω z F

theorem Contact.punctured (b : Contact Ω z F) :
    ∀ᶠ y in 𝓝 z, y ≠ z → F y ∈ Ω := by
  obtain ⟨c,t,h⟩ := b.gap
  filter_upwards [h] with y hy e
  exact hy (mem_ball_self (mul_pos t (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr e)))))

theorem Contact.at_frontier (b : Contact Ω z F) : F z ∈ frontier (Ω : Set (H n)) := by
  rw [Ω.isOpen.frontier_eq]
  refine ⟨?_,b.hit⟩
  have t := b.analytic.continuousAt
  exact mem_closure_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds
    (s := ({z}ᶜ : Set ℂ)) t) (by
      filter_upwards [b.punctured.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy e
      exact hy e)

/-- The translation comes from a nearest point of the complement. -/
def shift (D : H n) (g : ℂ → ℂ) (z y : ℂ) :=
  Complex.exp (g y - g z) • D

theorem shift_analytic (a : AnalyticAt ℂ g z) (u : H n) :
    AnalyticAt ℂ (shift u g z) z :=
  (a.sub analyticAt_const).cexp.smul analyticAt_const

theorem shift_here (u : H n) (g : ℂ → ℂ) (z : ℂ) : shift u g z z = u := by
  simp [shift]

theorem shift_positive {u : H n} (t : 0 < ‖u‖) (g : ℂ → ℂ) (z y : ℂ) :
    0 < ‖shift u g z y‖ := by
  rw [shift,norm_smul,Complex.norm_exp]
  exact mul_pos (Real.exp_pos _) t

theorem shrink_inside (u : H n) (i : 0 < ‖u‖) (d : ‖u‖ ≤ depth Ω x)
    (s : ℝ) (hs : s ∈ Ioo 0 1) : x + u + (s:ℂ) • (-u) ∈ Ω := by
  apply interior_ball Ω x
  rw [add_assoc,smul_neg,← sub_eq_add_neg,show u - (s:ℂ) • u = (1-(s:ℂ)) • u by rw [sub_smul,one_smul],
    mem_ball,dist_eq_norm,
    add_sub_cancel_left,norm_smul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hs.2)]
  exact (mul_lt_of_lt_one_left i (by linarith [hs.1])).trans_le d

end ANNS.ChapterIII.Cartan.Boundary

