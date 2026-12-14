module

public import ANNS.ChapterI.EllipticDifferenceRecovery

/-! # Iterated difference estimates for elliptic systems

The common mesh allows arbitrary order without introducing bounds on the unknown higher jets.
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

variable {n r m : ℕ} {U : Set (Chart n)} {A : Coefficients n r m}
    {F : Fin r → ℕ → Chart n → ℂ}


theorem quotients_operator (hU : IsOpen U) (hA : ∀ z a b,ContDiff ℝ ∞ (fun x ↦ A z x a b))
    (hF : ∀ b t,ContDiff ℝ ∞ (F b t)) (w : List (Fin n))
    (hl : ∀ z : List (Fin n),z.length < w.length → ∀ b,LocalJets U m (quotients z (F b)))
    (a : Fin r) (ho : LocallyNull U (quotients w (operatorFamily A F a))) :
    LocallyNull U (operatorFamily A (fun b ↦ quotients w (F b)) a) := by
  let f := fun (z : JetIndex n m) b t ↦ diff (canonicalWord z.2) (F b t)
  let c := fun (z : JetIndex n m) b (_ : ℕ) (x : Chart n) ↦ A z x a b
  have h (z : JetIndex n m) (b : Fin r) := difference_commutator (G := f z b)
    (F := c z b) hU (regularFactor_of_smooth (hA z a b)) w (by
      intro v hv K hs hK
      unfold f
      rw [← diff_quotients _ _ (hF b)]
      exact (hl v hv b K hs hK).small _ (by rw [canonicalWord_length]; exact Nat.le_of_lt_succ z.1.isLt))
  refine (ho.sub (LocallyNull.sum Finset.univ (fun z ↦ LocallyNull.sum Finset.univ (h z)))).congr ?_
  intro t x _
  change quotients w (fun s y ↦ ∑ z,∑ b,c z b s y * f z b s y) t x - _ = _
  simp only [quotients_sum,Finset.sum_sub_distrib,sub_sub_cancel]
  unfold operatorFamily applyOperator
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro b _
  unfold f
  rw [← diff_quotients _ _ (hF b)]
  rfl

theorem all_quotient_jets (hU : IsOpen U) (hm : 0 < m)
    (hA : ∀ z a b,ContDiff ℝ ∞ (fun x ↦ A z x a b)) (hw : WindowEstimate A U)
    (hF : ∀ b t,ContDiff ℝ ∞ (F b t)) (hf : ∀ b,LocalJets U m (F b))
    (ho : ∀ w a, LocallyNull U (quotients w (operatorFamily A F a)))
    (w : List (Fin n)) (b : Fin r) : LocalJets U m (quotients w (F b)) := by
  suffices H : ∀ k,∀ v : List (Fin n),v.length ≤ k → ∀ d, LocalJets U m (quotients v (F d)) from
    H _ w le_rfl b
  intro k
  induction k with
  | zero =>
    intro v hv
    rw [show v = [] from List.length_eq_zero_iff.mp (by omega)]
    exact hf
  | succ k ih =>
    intro v hv
    cases v with
    | nil => exact hf
    | cons i v =>
      rw [List.length_cons] at hv
      apply recover_local_jets hU hA hw (fun d ↦ quotients_smooth (hF d) (i::v))
      · exact fun d ↦ LocalJets.difference hU i (quotients_smooth (hF d) v)
          (ih v (by omega) d) (by omega)
      · exact fun a ↦ quotients_operator hU hA hF (i::v)
          (fun z hz ↦ ih z (by rw [List.length_cons] at hz; omega)) a (ho _ a)

end ANNS.EllipticLocal
