module

public import ANNS.ChapterIII.NegativeAxis

/-! # ANNS III.2.148. A common closed cylinder and the compact family of boundary circles -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Boundary.Supporting.Chart

open Filter Metric Set ComplexTangent Hypersurface Defining NormalCoordinates
open scoped ContDiff Topology Matrix ComplexOrder
variable {m : ℕ} {x : H (m+1)} {Ω : Opens (H (m+1))} {ρ : H (m+1) → ℝ}
variable {r : Fin m → ℝ} {R : Base m → ℝ} {A : Adapted ρ x r}
variable (a : Chart Ω ρ x r) {i : Fin m} {δ t : ℝ}

/-- Normal coordinates of the discs. The same δ can be used for both
    the horizontal radius and the maximum height. -/
def point (i : Fin m) (δ t : ℝ) (z : ℂ) := axis i ((δ:ℂ) * z) t

def disc (i : Fin m) (δ t : ℝ) (z : ℂ) := a.phi (point i δ t z)

def circles (i : Fin m) (δ : ℝ) :=
  (fun p : ℂ × ℝ => a.disc i δ p.2 p.1) '' (sphere 0 1 ×ˢ Icc 0 δ)

structure Fits (i : Fin m) (δ : ℝ) : Prop where
  pos : 0 < δ
  region : ∀ z ∈ closedBall (0:ℂ) 1, ∀ t ∈ Icc 0 δ, point i δ t z ∈ a.phi.source
  side : ∀ z ∈ closedBall (0:ℂ) 1, ∀ t ∈ Icc 0 δ, z ≠ 0 ∨ 0 < t → a.disc i δ t z ∈ Ω

theorem cylinder (k : r i < 0) : ∃ δ, a.Fits i δ := by
  obtain ⟨δ,l,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (a.negative k)
  have d (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 1) (t : ℝ) (ht : t ∈ Icc 0 δ) :
      ((δ:ℂ)*z,t) ∈ closedBall ((0:ℂ),(0:ℝ)) δ := by
    rw [mem_closedBall,Prod.dist_eq,max_le_iff]
    constructor
    · rw [dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos l]
      exact mul_le_of_le_one_right l.le (by simpa [mem_closedBall] using hz)
    · simpa [Real.dist_eq,abs_of_nonneg ht.1] using ht.2
  refine ⟨δ,l,fun z hz t ht => (h (d z hz t ht)).1,fun z hz t ht u =>
    (h (d z hz t ht)).2 ht.1 ?_⟩
  exact u.imp_left fun j => mul_ne_zero (by exact_mod_cast l.ne') j

variable {a}

theorem Fits.analytic (k : a.Fits i δ) (h : t ∈ Icc 0 δ) :
    AnalyticOnNhd ℂ (a.disc i δ t) (closedBall 0 1) := by
  intro z hz
  have y : AnalyticAt ℂ (fun w : ℂ => (δ:ℂ) * w) z := analyticAt_const.mul analyticAt_id
  have e : AnalyticAt ℂ (point i δ t) z := (axis_analytic i _ t).comp_of_eq y rfl
  exact (a.hol _ (k.region z hz t h)).comp_of_eq e rfl

theorem Fits.inside (k : a.Fits i δ) (h : t ∈ Ioc 0 δ) :
    MapsTo (a.disc i δ t) (closedBall 0 1) Ω :=
  fun z hz => k.side z hz t ⟨h.1.le,h.2⟩ (Or.inr h.1)

theorem Fits.joint (k : a.Fits i δ) :
    ContinuousOn (fun p : ℂ × ℝ => a.disc i δ p.2 p.1) (closedBall 0 1 ×ˢ Icc 0 δ) := by
  have e : Continuous (fun p : ℂ × ℝ => point i δ p.2 p.1) :=
    (axis_continuous i).comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  exact a.hol.continuousOn.comp e.continuousOn
    (fun p hp => k.region _ hp.1 _ hp.2)

theorem Fits.compact (k : a.Fits i δ) : IsCompact (a.circles i δ) :=
  ((isCompact_sphere (0:ℂ) 1).prod isCompact_Icc).image_of_continuousOn
    (k.joint.mono (fun _ j => ⟨sphere_subset_closedBall j.1,j.2⟩))

theorem Fits.contains (k : a.Fits i δ) : a.circles i δ ⊆ Ω := by
  rintro _ ⟨p,⟨hp,ht⟩,rfl⟩
  exact k.side _ (sphere_subset_closedBall hp) _ ht (Or.inl (norm_pos_iff.mp
    ((mem_sphere_zero_iff_norm.mp hp).symm ▸ one_pos)))

end ANNS.ChapterIII.Cartan.Boundary.Supporting.Chart
