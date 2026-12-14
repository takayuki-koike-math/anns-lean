module

public import ANNS.ChapterI.EllipticExpressionMatrix
public import ANNS.ChapterI.EllipticJetAlgebra

/-! # The second commutator of a second-order differential operator is twice its principal symbol
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

open scoped ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r m} {x : Chart n} {U K : Set (Chart n)}


variable {a f : Chart n → ℂ}

theorem second_product (ho : IsOpen U) (hx : x ∈ U)
    (ha : ContDiffOn ℝ ∞ a U) (hf : ContDiffOn ℝ ∞ f U) (i j : Fin n) :
    diff [i,j] (fun y ↦ a y * f y) x =
      diff [i,j] a x * f x + diff [j] a x * diff [i] f x +
      (diff [i] a x * diff [j] f x + a x * diff [i,j] f x) := by
  have h1 := diff_smooth ho ha [j]
  have h2 := diff_smooth ho hf [j]
  have he : EqOn (diff [j] (fun y ↦ a y * f y))
      (fun y ↦ diff [j] a y * f y + a y * diff [j] f y) U :=
    fun z hz ↦ derivative_mul ho ha hf j z hz
  refine (diff_congr ho he [i] hx).trans ?_
  rw [derivative_add (h1.mul hf) (ha.mul h2) i x hx ho,
    derivative_mul ho h1 hf i x hx,derivative_mul ho ha h2 i x hx]
  rfl

theorem double_word (ho : IsOpen U) (hx : x ∈ U) (ha : ContDiffOn ℝ ∞ a U)
    (hf : ContDiffOn ℝ ∞ f U) (ξ : Chart n) (he : ∀ i,diff [i] a x = realCovector ξ i)
    (w : List (Fin n)) (hw : w.length ≤ 2) :
    diff w (fun y ↦ a y * (a y * f y)) x - 2 * a x * diff w (fun y ↦ a y * f y) x +
      a x ^ 2 * diff w f x = 2 * topWord 2 w ξ * f x := by
  match w with
  | [] =>
    simp [topWord,diff_nil]
    ring
  | [i] =>
    rw [derivative_mul ho ha (ha.mul hf) i x hx,derivative_mul ho ha hf i x hx]
    simp [topWord]
    ring
  | [i,j] =>
    rw [second_product ho hx ha (ha.mul hf),second_product ho hx ha hf,
      derivative_mul ho ha hf i x hx,derivative_mul ho ha hf j x hx]
    simp only [topWord,List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,ite_true,he]
    ring
  | _ :: _ :: _ :: _ => simp at hw

theorem double_entry (ho : IsOpen U) (hx : x ∈ U) (ha : ContDiffOn ℝ ∞ a U)
    (hf : ContDiffOn ℝ ∞ f U) (ξ : Chart n) (he : ∀ i,diff [i] a x = realCovector ξ i)
    (Q : Coefficients n r 2) (i j : Fin r) :
    systemEntry Q i j (fun y ↦ a y * (a y * f y)) x -
      2 * a x * systemEntry Q i j (fun y ↦ a y * f y) x +
      a x ^ 2 * systemEntry Q i j f x =
      2 * (symbolMatrix Q x (realCovector ξ) i j * f x) := by
  rw [top_entries]
  simp only [systemEntry,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  have hw : (canonicalWord z.2).length ≤ 2 := by
    rw [canonicalWord_length]
    exact Nat.le_of_lt_succ z.1.isLt
  linear_combination Q z x i j * double_word ho hx ha hf ξ he _ hw

theorem double_operator (ho : IsOpen U) (hx : x ∈ U) (ha : ContDiffOn ℝ ∞ a U)
    {v : Chart n → Fiber r} (hv : ContDiffOn ℝ ∞ v U) (ξ : Chart n)
    (he : ∀ i,diff [i] a x = realCovector ξ i) (Q : Coefficients n r 2) :
    applyOperator Q (fun y ↦ a y • a y • v y) x -
      (2 * a x) • applyOperator Q (fun y ↦ a y • v y) x +
      (a x ^ 2) • applyOperator Q v x =
      (2:ℂ) • symbol Q x (realCovector ξ) (v x) := by
  funext i
  have hr (f : Chart n → Fiber r) : applyOperator Q f x i =
      ∑ j,systemEntry Q i j (fun y ↦ f y j) x :=
    run_entries Q (fun b y ↦ f y b) i x
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hr,symbol,
    Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ double_entry ho hx ha (contDiffOn_pi.mp hv j) ξ he Q i j

end ANNS.EllipticLocal
