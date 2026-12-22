module

public import ANNS.ChapterIII.FiberLaurentRecovery

/-! # ANNS III.2.205–207. Change of frame and restriction to circles -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Laurent

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Set Function Metric Filter ANNS.AnnularCauchy Oka.Cauchy
open scoped Real Topology
variable {R S r ρ : ℝ} {u w z : ℂ} {n k : ℤ} {f g : ℂ → ℂ}

variable {a b : ℤ → ℂ}

theorem SeriesOn.congr (h : SeriesOn R f a) (e : EqOn f g (Loop R)) : SeriesOn R g a := by
  intro z hz
  rw [← e hz]
  exact h z hz

theorem SeriesOn.rotate (h : SeriesOn R f a) (hu : ‖u‖ = 1) :
    SeriesOn R (fun z => f (u*z)) (fun n => u^n * a n) := by
  intro z hz
  have hm : u*z ∈ Loop R := mem_sphere_zero_iff_norm.mpr (by
    rw [norm_mul,hu,one_mul,mem_sphere_zero_iff_norm.mp hz])
  refine (h _ hm).congr_fun fun k => ?_
  rw [mul_zpow]
  ring

theorem SeriesOn.sub (h : SeriesOn R f a) (k : SeriesOn R g b) :
    SeriesOn R (fun z => f z - g z) (fun n => a n - b n) := by
  intro z hz
  exact ((h z hz).sub (k z hz)).congr_fun fun _ => sub_mul _ _ _

theorem SeriesOn.add (h : SeriesOn R f a) (k : SeriesOn R g b) :
    SeriesOn R (fun z => f z + g z) (fun n => a n + b n) := by
  intro z hz
  exact ((h z hz).add (k z hz)).congr_fun fun _ => add_mul _ _ _

theorem of_annulus (hr : 0 < r) (hf : DifferentiableOn ℂ f (annulus r S))
    (h : R ∈ Ioo r S) : SeriesOn R f (coeff r S f) := by
  intro z hz
  have e := mem_sphere_zero_iff_norm.mp hz
  exact laurent hr (h.1.trans h.2) hf ⟨h.1.trans_eq e.symm,e.trans_lt h.2⟩

theorem common (hr : 0 < r) (hf : DifferentiableOn ℂ f (annulus r S))
    (h : R ∈ Ioo r S) (k : ρ ∈ Ioo r S) : SeriesOn R f (coefficient ρ f) := by
  rw [show coefficient ρ f = coeff r S f from
    funext ((of_annulus hr hf k).recover (hr.trans k.1))]
  exact of_annulus hr hf h

theorem SeriesOn.singleton (h : SeriesOn R f a) (hs : ∀ k ≠ n, a k = 0)
    (hz : z ∈ Loop R) : f z = a n * z ^ n := by
  refine (h z hz).unique (hasSum_single n ?_)
  exact fun k hk => by rw [hs k hk,zero_mul]

theorem SeriesOn.constant (h : SeriesOn R f a) (hs : ∀ k ≠ 0, a k = 0)
    (hz : z ∈ Loop R) : f z = a 0 := by
  rw [h.singleton hs hz,zpow_zero,mul_one]

end ANNS.ChapterIII.FiberExpansion.Laurent
