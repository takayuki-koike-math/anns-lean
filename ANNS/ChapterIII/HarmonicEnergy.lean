module

public import ANNS.ChapterIII.HarmonicRadius
public import ANNS.ChapterI.GreeneLapCalculus

/-! # ANNS III.2.154. The strict sign of the Laplacian of the squared radius of a harmonic immersion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1960000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity.RealModel

open ANNS.EllipticLocal Set Function Filter Bundle
open ComplexGeometry.AnalyticGeometry.Exhaustion
open scoped Manifold ContDiff Topology
variable {q m : ℕ} {X : Type} [TopologicalSpace X]
open ANNS.GreeneWu ANNS.GreeneWu.Beltrami
open scoped Bundle
set_option synthInstance.maxHeartbeats 360000
variable [ChartedSpace (Chart m) X] [IsManifold 𝓘(ℝ,Chart m) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,Chart m) x)]

theorem gradient_ne {u : X → ℝ} {x : X}
    (d : mfderiv 𝓘(ℝ,Chart m) 𝓘(ℝ) u x ≠ 0) : gradient m u x ≠ 0 := by
  intro e
  apply d
  ext v
  rw [← gradient_dual (n:=m) u x v,e,inner_zero_left]
  rfl

theorem energy_pos {u : X → ℝ} {x : X}
    (d : mfderiv 𝓘(ℝ,Chart m) 𝓘(ℝ) u x ≠ 0) : 0 < energy m u u x := by
  rw [energy_inner,real_inner_self_eq_norm_sq]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (gradient_ne d))

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart m) ∞ (Chart m)
    (fun x : X => TangentSpace 𝓘(ℝ,Chart m) x)]
    {f : X → Fin q → ℝ}

theorem radius_sum (h : ∀ i, ContMDiff 𝓘(ℝ,Chart m) 𝓘(ℝ) ∞ (fun y => f y i) ∧
    lap m (fun y => f y i) = 0) (s : Finset (Fin q)) :
    ContMDiff 𝓘(ℝ,Chart m) 𝓘(ℝ) ∞ (fun y => ∑ i ∈ s, (f y i)^2) ∧
    ∀ x, lap m (fun y => ∑ i ∈ s, (f y i)^2) x =
      -2 * ∑ i ∈ s, energy m (fun y => f y i) (fun y => f y i) x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨contMDiff_const,fun x => by rw [lap_const,mul_zero];rfl⟩
  | @insert i s hi ih =>
    have ha := (h i).1
    have he : ContMDiff 𝓘(ℝ,Chart m) 𝓘(ℝ) ∞ (fun y => (f y i)^2) := by
      simp only [sq]
      exact ha.mul ha
    simp only [Finset.sum_insert hi]
    refine ⟨he.add ih.1,fun x => ?_⟩
    have j := congrFun (lap_add he ih.1) x
    rw [Pi.add_apply (f:=lap m _) (g:=lap m _), lap_square ha x, (h i).2, Pi.zero_apply, ih.2] at j
    exact j.trans (by ring)

theorem strict_radius (l : 0 < m)
    (e : Manifold.IsSmoothEmbedding 𝓘(ℝ,Chart m) 𝓘(ℝ,Fin q → ℝ) ∞ f)
    (h : ∀ i, ContMDiff 𝓘(ℝ,Chart m) 𝓘(ℝ) ∞ (fun y => f y i) ∧
      lap m (fun y => f y i) = 0) :
    ContMDiff 𝓘(ℝ,Chart m) 𝓘(ℝ) ∞ (radius f) ∧ ∀ x, lap m (radius f) x < 0 := by
  have j := radius_sum h Finset.univ
  refine ⟨j.1,fun x => ?_⟩
  unfold radius
  rw [j.2]
  apply mul_neg_of_neg_of_pos (by norm_num)
  refine Finset.sum_pos' ?_ ?_
  · intro i _
    rw [energy_inner,real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  · obtain ⟨i,hi⟩ := immersion_nonzero l e x
    exact ⟨i,Finset.mem_univ _,energy_pos hi⟩

end ANNS.ChapterIII.QConvexity.RealModel
