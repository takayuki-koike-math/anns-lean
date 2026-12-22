module

public import ANNS.ChapterIII.FiberRadialDomain

/-! # ANNS III.2.205–207. Intrinsic fibre coefficients, independence of the radius, and the regular centre -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Laurent

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Set Function Metric Filter ANNS.AnnularCauchy Oka.Cauchy
open scoped Real Topology
variable {R S r ρ : ℝ} {u w z : ℂ} {n k : ℤ} {f g : ℂ → ℂ}
open Kazama Kazama.Suspension
variable {A D : Opens ℂ} {s : ℝ} {b : Bool}

def baseRadius (A : Opens ℂ) : ℝ := if h : Radial A then h.exists_radius.choose else 1

def expand (A : Opens ℂ) (f : ℂ → ℂ) := coefficient (baseRadius A) f

theorem Radial.base (h : Radial A) : Radius A (baseRadius A) := by
  rw [baseRadius,dite_eq_left h]
  exact h.exists_radius.choose_spec

theorem Radial.series (h : Radial A) (hf : AnalyticOnNhd ℂ f A) (q : Radius A R) :
    SeriesOn R f (expand A f) := by
  obtain ⟨_,_,p,k,l,e⟩ := h.annular q h.base
  exact common p (hf.differentiableOn.mono e) k l

theorem Radial.extract (h : Radial A) (hf : AnalyticOnNhd ℂ f A) (q : Radius A R) (n : ℤ) :
    coefficient R f n = expand A f n :=
  (h.series hf q).recover q.1 n

theorem Radial.restrict (h : Radial A) (p : Radial D) (i : D ≤ A)
    (hf : AnalyticOnNhd ℂ f A) : expand D f = expand A f := by
  exact funext (h.extract hf ⟨p.base.1,i p.base.2⟩)

theorem Radial.bound (h : Radial A) (hf : AnalyticOnNhd ℂ f A) (q : Radius A R)
    (n : ℤ) {M : ℝ} (p : ∀ z ∈ Loop R, ‖f z‖ ≤ M) :
    ‖expand A f n‖ ≤ M * R^(-n) := by
  rw [← h.extract hf q]
  exact coefficient_bound q.1 n p

def positivePart (f : ℂ → ℂ) : ℤ → ℂ
  | .ofNat n => taylorCoeff f n
  | .negSucc _ => 0

theorem Radial.ball (h : Radial A) (hz : 0 ∈ A) (q : Radius A R) :
    Metric.ball (0:ℂ) R ⊆ (A : Set ℂ) := by
  intro x hx
  by_cases e : x = 0
  · exact e ▸ hz
  rw [mem_ball,dist_zero_right] at hx
  exact h.le q e hx.le

theorem Radial.taylor (h : Radial A) (hf : AnalyticOnNhd ℂ f A) (hz : 0 ∈ A)
    (hw : w ∈ A) : HasSum (fun k : ℤ => positivePart f k * w^k) (f w) := by
  have ht : ∃ R, Radius A R ∧ ‖w‖ < R := by
    by_cases e : w = 0
    · exact ⟨_,h.base,by rw [e,norm_zero];exact h.base.1⟩
    obtain ⟨R,k,q⟩ := (h.contains hw e).out
    exact ⟨R,q,k⟩
  obtain ⟨R,q,k⟩ := ht
  have s := taylor_sum (hf.differentiableOn.mono (h.ball hz q)) (show w ∈ Metric.ball (0:ℂ) R by
    rwa [mem_ball,dist_zero_right])
  rw [← indices.hasSum_iff]
  rw [← add_zero (f w)]
  apply HasSum.sum
  · refine s.congr_fun ?_
    intro j
    change taylorCoeff f j * w ^ (j:ℤ) = _
    rw [zpow_natCast]
  · refine (show HasSum (fun _ : ℕ => (0:ℂ)) 0 from hasSum_zero).congr_fun ?_
    intro j
    exact zero_mul _

theorem Radial.regular (h : Radial A) (hf : AnalyticOnNhd ℂ f A) (hz : 0 ∈ A) :
    expand A f = positivePart f :=
  (h.series hf h.base).unique (fun _ hw => h.taylor hf hz (h.circle h.base hw)) h.base.1

theorem Radial.negative (h : Radial A) (hf : AnalyticOnNhd ℂ f A) (hz : 0 ∈ A)
    (hn : n < 0) : expand A f n = 0 := by
  rw [h.regular hf hz]
  cases n with
  | ofNat j => exact False.elim ((Int.natCast_nonneg j).not_gt hn)
  | negSucc j => rfl

theorem Radial.sum (h : Radial A) (hf : AnalyticOnNhd ℂ f A) (hw : w ∈ A) :
    HasSum (fun k : ℤ => expand A f k * w^k) (f w) := by
  by_cases hz : w = 0
  · subst w
    rw [h.regular hf hw]
    exact h.taylor hf hw hw
  exact h.series hf (h.contains hw hz) w (mem_sphere_zero_iff_norm.mpr rfl)

theorem Radial.ext (h : Radial A) (hf : AnalyticOnNhd ℂ f A)
    (hg : AnalyticOnNhd ℂ g A) (e : expand A f = expand A g) : EqOn f g (A : Set ℂ) := by
  intro w hw
  have s := h.sum hf hw
  rw [e] at s
  exact s.unique (h.sum hg hw)

end ANNS.ChapterIII.FiberExpansion.Laurent


