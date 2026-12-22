module

public import ANNS.ChapterIII.DiskAnalyticBranches
public import ANNS.ChapterIII.ExhaustionBall

/-! # ANNS III.2.88. Keeping a positive quadratic perturbation available at successive maxima. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.DiskExtension

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Plurisubharmonic Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second
variable {n m k q : ℕ} {U V Z W K : Set (H n)} {x p : H n} {u v h : H n → ℝ}
    {c b t : ℝ}
open Parametrization Oka.FiniteMap
open Plurisubharmonic.Envelope Poles
open Atlas.Removal
variable {f g : H n → WithBot ℝ} {d : H n → ℂ}
open Plurisubharmonic.Strict AnalyticGeometry.Exhaustion
open scoped ComplexConjugate

theorem q_continuous (p : H n) : Continuous (distanceSq p) :=
  smooth_square.continuous.comp (continuous_id.sub continuous_const)

theorem q_self (p : H n) : distanceSq p p = 0 := by
  simp [distanceSq,square,FubiniStudy.sq]

theorem q_nonneg (p z : H n) : 0 ≤ distanceSq p z := FubiniStudy.sq_nonneg _

theorem q_pos {p z : H n} (h : z ≠ p) : 0 < distanceSq p z :=
  FubiniStudy.sq_pos (sub_ne_zero.mpr h)

theorem q_zero (z : H n) : distanceSq 0 z = square z := by rw [distanceSq,sub_zero]

def dual (p z : H n) : ℂ := ∑ i, z i * conj (p i)

theorem dual_analytic (p z : H n) : AnalyticAt ℂ (dual p) z := by
  let g (i : Fin n) (z : H n) := z i * conj (p i)
  rw [show dual p = ∑ i, g i from funext fun w => (Finset.sum_apply w Finset.univ g).symm]
  exact Finset.analyticAt_sum _ fun i _ =>
    ((ContinuousLinearMap.proj i : H n →L[ℂ] ℂ).analyticAt z).mul analyticAt_const

theorem q_formula (p z : H n) : distanceSq p z = square z + square p - 2 * (dual p z).re := by
  unfold distanceSq square FubiniStudy.sq dual
  rw [Complex.re_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    simpa only [Complex.normSq_eq_norm_sq,Pi.sub_apply] using Complex.normSq_sub (z i) (p i)

theorem q_difference (p x : H n) :
    Psh univ (Plane.ofReal fun z => distanceSq p z - distanceSq x z) := by
  let g : H n → ℂ := dual x - dual p
  have hg : AnalyticOnNhd ℂ g univ := fun z _ => (dual_analytic _ _).sub (dual_analytic _ _)
  have hp := log_psh (f := Complex.exp ∘ g) isOpen_univ fun z h => (hg z h).cexp
  apply (hp.add (constant _ (↑(square p - square x))) isOpen_univ).congr isOpen_univ
  intro z _
  change single (Complex.exp (g z)) + (↑(square p - square x) : WithBot ℝ) = _
  rw [single,ite_eq_right (Complex.exp_ne_zero _),Complex.norm_exp,Real.log_pow,
    Real.log_exp,← WithBot.coe_add,Plane.ofReal,q_formula,q_formula]
  simp only [g,Pi.sub_apply,Complex.sub_re,Nat.cast_ofNat]
  congr 1
  ring

theorem test_const (U : Set (H n)) (c : ℝ) : Tests U (fun _ => c) :=
  (Tests.of_psh (u := fun _ => c) isOpen_univ (constant _ _)).mono (subset_univ _)

theorem test_q (U : Set (H n)) (hc : 0 < c) : Tests U (fun z => c * square z) :=
  (Tests.of_psh isOpen_univ (square_psh univ isOpen_univ hc)).mono (subset_univ _)

theorem test_difference (U : Set (H n)) (p x : H n) :
    Tests U (fun z => distanceSq p z - distanceSq x z) :=
  (Tests.of_psh isOpen_univ (q_difference p x)).mono (subset_univ _)

def Strong (U : Set (H n)) (u : H n → ℝ) :=
  ∃ ε : ℝ, 0 < ε ∧ Tests U (fun z => u z - ε * square z)

theorem Strong.mono (hu : Strong U u) (hi : V ⊆ U) : Strong V u := by
  obtain ⟨ε,he,h⟩ := hu
  exact ⟨ε,he,h.mono hi⟩

theorem Strong.tests (hu : Strong U u) : Tests U u := by
  obtain ⟨ε,he,h⟩ := hu
  have e : (fun z => u z - ε * square z) + (fun z => ε * square z) = u :=
    funext fun _ => sub_add_cancel _ _
  exact e ▸ h.add (test_q U he)

theorem Strong.add (hu : Strong U u) (hv : Tests U v) : Strong U (u+v) := by
  obtain ⟨ε,he,h⟩ := hu
  refine ⟨ε,he,?_⟩
  convert h.add hv using 1
  funext z
  simp only [Pi.add_apply]
  ring

theorem make_strong (hu : Tests U u) (hc : 0 < c) :
    Strong U (fun z => u z + c * square z) := by
  exact ⟨c,hc,by simpa only [add_sub_cancel_right] using hu⟩

theorem Strong.lower (hu : Strong U u) (p : H n) :
    ∃ v : H n → ℝ, Strong U v ∧ v p = u p ∧ ∀ z, z ≠ p → v z < u z := by
  obtain ⟨ε,he,h⟩ := hu
  refine ⟨fun z => u z - ε/2 * distanceSq p z,⟨ε/2,half_pos he,?_⟩,
    by simp [q_self],fun z hz => sub_lt_self _ (mul_pos (half_pos he) (q_pos hz))⟩
  convert h.add ((test_difference U 0 p).scale_pos (half_pos he)) using 1
  funext z
  simp only [Pi.add_apply,q_zero]
  ring

end ANNS.ChapterIII.DiskExtension

