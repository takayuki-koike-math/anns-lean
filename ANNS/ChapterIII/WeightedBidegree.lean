module

public import ANNS.ChapterIII.WeightedConvergence
public import ANNS.ChapterIII.TensorBidegree
public import ANNS.ChapterIII.CurrentReality

/-! # ANNS III.2.100. Pure bidimension and reality for locally integrable real weights -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1670000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open scoped BoundedContinuousFunction

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {g r : H n → ℝ}

namespace Piece

variable (P : Piece p n)

theorem pure (hg : P.L1 g) : Bidimension p p (P.integral (Ω := Ω) hg) := by
  intro j k hn η hη
  refine form_induction (fun θ ↦ P.integral hg θ = 0) ?_ (map_zero _) ?_ ?_ hη
  · intro φ A B
    rw [integral_simple]
    apply integral_eq_zero_of_ae
    filter_upwards with z
    rw [coeff,Frame.sample_apply,other_degree _ (basis_type A B) hn,mul_zero,zero_mul]
    rfl
  · intro r t hr ht
    rw [map_add,hr,ht,add_zero]
  · intro c r hr
    rw [map_smul,hr,smul_zero]

theorem sample_bar (L : H p →L[ℂ] H n) (v : Alg n) :
    Frame.sample L (barAlg n v) = conj (Frame.sample L v) := by
  rw [Frame.sample_apply,Frame.sample_apply,complex_density,complex_density,back_bar,density_bar]
  simp [map_ofNat]

theorem real (hg : P.L1 g) (η : Field (Test Ω) n) :
    P.integral hg (barField (testBar Ω) η) = conj (P.integral hg η) := by
  induction η using TensorProduct.inductionOn with
  | tmul φ v =>
    rw [barField_basic,integral_simple,integral_simple,← integral_conj]
    apply integral_congr_ae
    filter_upwards with z
    rw [coeff,coeff,sample_bar]
    change _ * barTest φ _ = _
    simp only [barTest_apply,map_mul,Complex.conj_ofReal]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]

end Piece

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
