module

public import ANNS.ChapterIII.HessianFrames
public import ANNS.ChapterI.GreeneRealProducts

/-! # ANNS III.2.154. At a critical point the first order terms in a divergence operator vanish -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity.RealModel

open Set Filter Function ANNS.EllipticLocal Jet
open scoped ContDiff Topology Manifold
variable {n m : ℕ}

open ANNS.GreeneWu

variable {U : Set (Chart m)} {P : Divergence m} {f : Chart m → ℝ} {x : Chart m}

theorem flux_at_critical (h : P.Good U) (o : IsOpen U) (s : ContDiffOn ℝ ∞ f U)
    (u : x ∈ U) (c : fderiv ℝ f x = 0) (i j : Fin m) :
    rd i (P.flux f i j) x =
      P.ρ x * P.a x i j * sndD f x (Pi.basisFun ℝ (Fin m) i) (Pi.basisFun ℝ (Fin m) j) := by
  have e : rd j f x = 0 := by rw [rd,c];rfl
  have k : ContDiffAt ℝ 2 f x := (s.contDiffAt (o.mem_nhds u)).of_le (by simp)
  unfold Divergence.flux
  rw [rd_mul o (h.coeff i j) (rd_smooth o s j) i u,e,mul_zero,zero_add]
  exact congrArg (P.coeff i j x * ·) (eval_fderiv k _ _)

theorem delta_at_critical (h : P.Good U) (o : IsOpen U) (s : ContDiffOn ℝ ∞ f U)
    (u : x ∈ U) (c : fderiv ℝ f x = 0) :
    -P.delta f x = contraction (P.a x) (fderiv ℝ (fderiv ℝ f) x) := by
  rw [Divergence.delta,neg_mul,neg_neg,contraction]
  simp only [Finset.mul_sum,flux_at_critical h o s u c,sndD]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hp := (h.positive _ u).ne'
  field_simp

theorem pair_of_delta {D : Divergence (2*n)} {W : Set (R n)} {y : R n} {g : R n → ℝ}
    (h : D.Good W) (o : IsOpen W) (s : ContDiffOn ℝ ∞ g W)
    (u : y ∈ W) (c : fderiv ℝ g y = 0) (p : D.delta g y < 0)
    (b : Fin (2*n) → R n)
    (e : ∀ i j, ∑ k, b k i * b k j = D.a y i j)
    (r : ∀ i j, ∑ k, J n (b k) i * J n (b k) j = D.a y i j) :
    PositivePair g y :=
  pair_pos (fderiv ℝ (fderiv ℝ g) y) b e r
    (by rw [← delta_at_critical h o s u c];exact neg_pos.mpr p)

end ANNS.ChapterIII.QConvexity.RealModel
