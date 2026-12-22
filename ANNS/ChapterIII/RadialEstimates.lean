module

public import ANNS.ChapterIII.RadialTaylor

/-! # ANNS §2.10. Directional Cauchy estimates propagate to the holomorphic hull -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Radial

open ANNS.ChapterII ANNS.ChapterII.Ringed Coherence Set
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Exhaustion ComplexTangent Plurisubharmonic
open scoped ContDiff Topology
variable {n : ℕ} {Ω : Opens (H n)} {v : H n → ℝ}
variable {M : SheafOfModules.{0} (holomorphicSheaf Ω)}
open Oka.Stein Oka.Grauert Oka.Grauert.Convexity Metric Filter
variable {U V : Set (H n)} {z : H n}
open ANNS.ChapterIII.Hartogs
variable {f : H n → ℂ} {x y u : H n} {r R : ℝ} {K : Set Ω}

variable {δ B : ℝ}

theorem line_near (h : R * δ ≤ r) (t : 0 < R) (d : ‖u‖ < δ)
    {a : ℂ} (b : a ∈ ball (0 : ℂ) R) : x + a • u ∈ ball x r := by
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul]
  rw [mem_ball,dist_zero_right] at b
  exact (mul_lt_mul' b.le d (norm_nonneg _) t).trans_le h

theorem line_diff (p : AnalyticOnNhd ℂ f Ω) (j : ball x r ⊆ Ω)
    (h : R * δ ≤ r) (t : 0 < R) (d : ‖u‖ < δ) :
    DifferentiableOn ℂ (fun a : ℂ => f (x + a • u)) (ball 0 R) := by
  intro a ha
  have e : AnalyticAt ℂ (fun b : ℂ => x + b • u) a :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  exact ((p _ (j (line_near h t d ha))).comp_of_eq e rfl).differentiableAt.differentiableWithinAt

theorem bound_at_hull (p : AnalyticOnNhd ℂ f Ω)
    (j : cthickening r ((Subtype.val : Ω → H n) '' K) ⊆ Ω)
    (m : ∀ y ∈ cthickening r ((Subtype.val : Ω → H n) '' K), ‖f y‖ ≤ B)
    (h : R * δ ≤ r) (t : 0 < R) {x : Ω}
    (i : x ∈ (Oka.Stein.manifold (H n) Ω).hull K) (k : ℕ)
    (y : H n) (d : y ∈ ball x.val δ) : ‖term f x.val k y‖ ≤ B / R^k := by
  rw [mem_ball,dist_eq_norm] at d
  let u := y - x.val
  let g := fun z => coeff (fun a => f (z + a • u)) k
  have a : AnalyticOnNhd ℂ g (Oka.AnalyticSheaf.ambientOpen Ω ⊤) := by
    rw [Oka.AnalyticSheaf.ambientOpen_top]
    exact fun z hz => analytic_direction (p z hz) k u
  apply i (Oka.AnalyticSheaf.sectionOfAnalytic Ω ⊤ g a)
  intro z hz
  have l : ball z.val r ⊆ cthickening r ((Subtype.val : Ω → H n) '' K) :=
    ball_subset_closedBall.trans (closedBall_subset_cthickening (E := (Subtype.val : Ω → H n) '' K) ⟨z,hz,rfl⟩ r)
  exact formula_109 t (line_diff p (l.trans j) h t d)
    (fun b hb => m _ (l (line_near h t d hb))) k

def continuation (f : H n → ℂ) (x y : H n) := ∑' k, term f x k y

theorem germ (p : AnalyticOnNhd ℂ f Ω) (i : x ∈ Ω) :
    continuation f x =ᶠ[𝓝 x] f := by
  obtain ⟨r,hr,j⟩ := Metric.mem_nhds_iff.mp (Ω.isOpen.mem_nhds i)
  filter_upwards [ball_mem_nhds x (half_pos hr)] with y hy
  rw [mem_ball,dist_eq_norm] at hy
  have s := coeff_hasSum (line_diff p j (R := 2) (by linarith) (by norm_num) hy)
    (z := 1) (by norm_num)
  simpa only [continuation,term,one_pow,mul_one,one_smul,show x + (y - x) = y by abel] using s.tsum_eq

end ANNS.ChapterIII.Cartan.Radial


