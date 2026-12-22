module

public import ANNS.ChapterIII.ContactLeviSign

public import ANNS.ChapterIII.NegativeLeviDisc

/-! # ANNS §2.10. From a negative defining-function gap to inward analytic discs -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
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
open InnerProductSpace Hypersurface Defining Levi Jet
open scoped Laplacian ComplexOrder ComplexConjugate
variable {ρ σ : H n → ℝ} {u : H n}

theorem Side.disc_room (a : Side Ω ρ (F z)) (h : AnalyticAt ℂ F z) (e : 0 < ε)
    (b : ∀ᶠ y in 𝓝 z, ρ (F y) ≤ -ε * ‖y-z‖^2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 z, ball (F y) (c * ‖y-z‖^2) ⊆ Ω := by
  obtain ⟨K,S,m,p⟩ := (a.smooth.of_le (show (1:ℕ∞ω) ≤ 2 by simp)).exists_lipschitzOnWith
  obtain ⟨r,t,j⟩ := Metric.mem_nhds_iff.mp (inter_mem m a.sign)
  let c := ε / ((K:ℝ)+1)
  have d : 0 < (K:ℝ)+1 := by positivity
  have q : ContinuousAt (fun y => c * ‖y-z‖^2 + dist (F y) (F z)) z :=
    (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).norm.pow 2)).add
      (h.continuousAt.dist continuousAt_const)
  refine ⟨c,div_pos e d,?_⟩
  filter_upwards [b,h.continuousAt.eventually m,q.eventually
    (gt_mem_nhds (show c * ‖z-z‖^2 + dist (F z) (F z) < r by simpa using t))] with y hy i l
  intro x hx
  have u := j (ball_subset_ball' (show c * ‖y-z‖^2 + dist (F y) (F z) ≤ r from le_of_lt l) hx)
  apply u.2.mpr
  have v := p.dist_le_mul x u.1 (F y) i
  rw [Real.dist_eq] at v
  have n := mul_lt_mul_of_pos_left (mem_ball.mp hx) d
  have w : ((K:ℝ)+1)*c = ε := mul_div_cancel₀ _ d.ne'
  rw [← mul_assoc,w] at n
  linarith [(abs_le.mp v).2,dist_nonneg (x := x) (y := F y)]

theorem Side.inward (a : Side Ω ρ (F z)) (h : AnalyticAt ℂ F z)
    (b : ∀ᶠ y in 𝓝 z, ρ (F y) ≤ 0) :
    ∃ (D : ℂ → H n) (r : ℝ), AnalyticAt ℂ D z ∧ 0 < r ∧
      ∀ᶠ y in 𝓝 z, ∀ s ∈ Ioo 0 r, F y + (s:ℂ) • D y ∈ Ω := by
  obtain ⟨u,k⟩ := a.outward
  let G := fun p : ℂ × ℝ => F p.1 - p.2 • u
  have y : ContinuousAt G (z,0) :=
    (h.continuousAt.comp continuousAt_fst).sub (continuousAt_snd.smul continuousAt_const)
  have j : Tendsto G (𝓝 (z,(0:ℝ))) (𝓝 (F z)) := by
    simpa only [G,zero_smul,sub_zero] using y.tendsto
  have v := j.prodMk_nhds (continuousAt_snd (p := (z,(0:ℝ)))).tendsto
  obtain ⟨A,t,B,s,i⟩ := mem_nhds_prod_iff.mp
    ((v.eventually (a.normal_growth k)).and (j.eventually a.sign))
  obtain ⟨r,d,m⟩ := Metric.mem_nhds_iff.mp s
  refine ⟨fun _ => -u,r,analyticAt_const,d,?_⟩
  filter_upwards [t,b] with w hw e
  intro l hl
  have g : l ∈ B := m (by simpa [mem_ball,Real.norm_eq_abs,abs_of_pos hl.1] using hl.2)
  obtain ⟨o,p⟩ := i (a := (w,l)) ⟨hw,g⟩
  rw [Complex.coe_smul,smul_neg,← sub_eq_add_neg]
  apply p.mpr
  have n : l/2 ≤ ρ (G (w,l) + l • u) - ρ (G (w,l)) := o hl.1.le
  rw [show G (w,l) + l • u = F w from sub_add_cancel _ _] at n
  linarith [hl.1]

theorem Side.contact (a : Side Ω ρ (F z)) (h : AnalyticAt ℂ F z) (e : 0 < ε)
    (b : ∀ᶠ y in 𝓝 z, ρ (F y) ≤ -ε * ‖y-z‖^2) : Contact Ω z F := by
  have i := a.defines.mem
  rw [Ω.isOpen.frontier_eq] at i
  exact ⟨i.2,h,a.disc_room h e b,a.inward h (b.mono fun _ q =>
    q.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr e.le) (sq_nonneg _)))⟩

end ANNS.ChapterIII.Cartan.Boundary
