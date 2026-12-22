module

public import ANNS.ChapterIII.ExhaustionTheorem

/-! # ANNS III.2.188. Convexity of a relatively closed analytic subset of a Euclidean ball -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1380000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

open Set Filter ComplexTangent Plurisubharmonic Plurisubharmonic.Space
open scoped Topology ComplexConjugate ContDiff
open Oka.Stein Oka.Grauert
variable {X : Type} [TopologicalSpace X] {A : Functions X} {n : ℕ}
variable {x : X} {v : X → ℝ} {Z : Set X} {U V : Opens X}

def affine (p w z : H n) : ℂ := ∑ i, (z i - p i) * conj (w i - p i)

theorem affine_analytic (p w z : H n) : AnalyticAt ℂ (affine p w) z := by
  let F (i : Fin n) (z : H n) := (z i - p i) * conj (w i - p i)
  have a : affine p w = ∑ i, F i :=
    funext fun x => (Finset.sum_apply x Finset.univ F).symm
  rw [a]
  exact Finset.analyticAt_sum _ fun i _ =>
    (((ContinuousLinearMap.proj i : H n →L[ℂ] ℂ).analyticAt z).sub
      analyticAt_const).mul analyticAt_const

theorem affine_self (p w : H n) : ‖affine p w w‖ = distanceSq p w := by
  have e : affine p w w = (FubiniStudy.sq (w - p) : ℂ) :=
    (FubiniStudy.sq_coe (w - p)).symm
  rw [e,Complex.norm_of_nonneg (FubiniStudy.sq_nonneg _)]
  rfl

theorem affine_bound (p w z : H n) :
    2 * ‖affine p w z‖ ≤ distanceSq p z + distanceSq p w := by
  unfold affine
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
  unfold distanceSq Strict.square FubiniStudy.sq
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,RCLike.norm_conj,Pi.sub_apply,Pi.sub_apply]
  nlinarith [_root_.sq_nonneg (‖z i - p i‖ - ‖w i - p i‖)]

/-- No comparison of the sup norm with the Euclidean norm in the
    definition of the hull is needed. Use an affine function depending on
    the point whose membership in the hull is being tested. -/
theorem hull_le {j : X → H n} (a : Presentation A j) {K : Set X}
    (p : H n) {t : ℝ} (l : ∀ y ∈ K, distanceSq p (j y) ≤ t) (h : x ∈ A.hull K) :
    distanceSq p (j x) ≤ t := by
  obtain ⟨s,b⟩ := a.pull ⊤ (affine p (j x)) (fun _ _ => affine_analytic _ _ _)
  have e (y : X) : A.val s y = affine p (j x) (j y) := b ⟨y,trivial⟩
  have r := h s ((t + distanceSq p (j x)) / 2) (fun y hy => by
    rw [e]
    linarith [affine_bound p (j x) (j y),l y hy])
  rw [e,affine_self] at r
  linarith

theorem quadratic_stein {j : X → H n} (a : Presentation A j) (p : H n)
    {ε : ℝ} (d : 0 < ε) (b : ∀ x, distanceSq p (j x) < ε)
    (c : ∀ t < ε, IsCompact {x | distanceSq p (j x) ≤ t}) : IsStein A := by
  apply a.stein
  intro K k
  have u : ∃ t < ε, ∀ y ∈ K, distanceSq p (j y) ≤ t := by
    rcases K.eq_empty_or_nonempty with rfl | n
    · exact ⟨0,d,fun _ h => h.elim⟩
    obtain ⟨x,_,h⟩ := k.exists_isMaxOn n
      (((distance_smooth p).continuous.comp a.embedding.continuous).continuousOn)
    exact ⟨_,b x,fun _ hy => h hy⟩
  obtain ⟨t,l,v⟩ := u
  exact (c t l).of_isClosed_subset (A.hull_closed K) (fun _ hx => hull_le a p v hx)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

