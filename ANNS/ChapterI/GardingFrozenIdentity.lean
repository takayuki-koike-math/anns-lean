module

public import ANNS.ChapterI.GardingLowerTerms

/-! # The exact frozen energy written as a balanced form with m derivatives on each side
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

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r (2*m)} {x : Chart n}

def balancedEnergy (A : Coefficients n r (2*m)) (f : Fin r → Chart n → ℂ) : ℂ :=
  ∑ a,∑ z : TopIndex n r (2*m),
    balancedTerm m (fun y ↦ entry A y a z) (canonicalWord z.1) (f a) (f z.2)

theorem testPair_const_right (a : ℂ) (f g : Chart n → ℂ) :
    testPair f (fun y ↦ a * g y) = a * testPair f g := by
  rw [testPair,testPair,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ mul_left_comm _ _ _)

theorem balancedTerm_const (f g : Cut n) (w : List (Fin n)) (d : ℂ) :
    balancedTerm m (fun _ ↦ d) w f.val.val g.val.val =
      testPair f.val.val (fun y ↦ d * diff w g.val.val y) := by
  rw [testPair_const_right,balancedTerm,movedTerm,testPair_const_right]
  conv_rhs =>
    rw [← List.take_append_drop m w,diff_append,testPair_word (w.take m) (smooth _ _ f.val)
      (diff_smooth_global _ (smooth _ _ g.val)) f.property]
  ring

def locked (A : Coefficients n r (2*m)) (x : Chart n) : Coefficients n r (2*m) :=
  fun z _ ↦ A z x

theorem frozenEnergy_eq (A : Coefficients n r (2*m)) (x : Chart n) (v : Fin r → Cut n) :
    frozenEnergy A x v = (balancedEnergy (locked A x) (raw v)).re := by
  unfold frozenEnergy pairing balancedEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [frozen,inner_sum]
  apply Finset.sum_congr rfl
  intro z _
  change _ = balancedTerm m (fun _ ↦ entry A x a z) (canonicalWord z.1) (v a).val.val (v z.2).val.val
  rw [balancedTerm_const]
  symm
  apply testPair_eq_inner (values_ae v a)
  filter_upwards [Lp.coeFn_smul (entry A x a z) (jet z.1 (v z.2)),jet_ae z.1 (v z.2)] with y hy hz
  rw [hy,Pi.smul_apply,hz,smul_eq_mul]
  rfl

end ANNS.EllipticLocal
