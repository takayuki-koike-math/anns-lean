module

public import ANNS.ChapterIII.WeightedFamily

/-! # ANNS III.2.100. Locally finite charts and the induced absolute mass near the singular locus. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2050000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open scoped BoundedContinuousFunction

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {g r : H n → ℝ}


namespace Piece

variable (Q : Piece p n)

/-- The partition weight is included exactly once. -/
def volumeTerm (g : H n → ℝ) : ℝ :=
  ∫ z in Q.box, |Q.w z| * |g (Q.F z)| * J (Q.L z)

theorem volumeTerm_eq (g : H n → ℝ) :
    Q.volumeTerm g = ∫ z in Q.box, ‖Q.coeff g (traceForm p n) z‖ := by
  apply integral_congr_ae
  filter_upwards with z
  rw [coeff,sample_apply,trace_value]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (J_nonneg _)]

theorem volumeTerm_nonneg (g : H n → ℝ) : 0 ≤ Q.volumeTerm g := by
  rw [volumeTerm_eq]
  exact integral_nonneg (fun _ => norm_nonneg _)

theorem volumeTerm_integrable (hg : Q.L1 g) :
    IntegrableOn (fun z => |Q.w z| * |g (Q.F z)| * J (Q.L z)) Q.box volume := by
  refine (Q.integrable_coeff hg (traceForm p n)).norm.congr ?_
  filter_upwards with z
  rw [coeff,sample_apply,trace_value]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (J_nonneg _)]

end Piece

/-- A (possibly infinite) family of compact chart pieces. The finite total
volume condition concerns the image in the ambient chart, even at singularities. -/
structure Series (p n : ℕ) where
  ι : Type
  sheet : ι → Piece p n
  finite : Summable (fun i => (sheet i).volumeTerm (fun _ => 1))

namespace Series

variable (P : Series p n)

def Inside (U : Opens (H n)) : Prop :=
  ∃ D : Set (H n), IsCompact D ∧ D ⊆ U ∧ ∀ i,MapsTo (P.sheet i).F (P.sheet i).box D

theorem Inside.maps {P : Series p n} (h : P.Inside U) (i : P.ι) :
    MapsTo (P.sheet i).F (P.sheet i).box U := by
  obtain ⟨_,_,hs,hf⟩ := h
  exact (hf i).mono_right hs

structure L1 (g : H n → ℝ) : Prop where
  piece : ∀ i,(P.sheet i).L1 g
  summable : Summable fun i => (P.sheet i).volumeTerm g

structure Admissible (u : H n → WithBot ℝ) : Prop where
  piece : ∀ i,(P.sheet i).Admissible u
  summable : Summable fun i => (P.sheet i).volumeTerm (realValue u)

theorem one : P.L1 (fun _ => 1) := ⟨fun i => (P.sheet i).one,P.finite⟩

theorem mass (ha : P.Admissible u) : P.L1 (realValue u) :=
  ⟨fun i => (ha.piece i).integrable,ha.summable⟩

theorem smooth_mass (hf : P.Inside U) (hg : ContinuousOn g U) : P.L1 g := by
  have hv i := (P.sheet i).of_continuous hg (hf.maps i)
  refine ⟨hv,?_⟩
  obtain ⟨D,hD,hs,hm⟩ := hf
  obtain ⟨M,hM⟩ := hD.exists_bound_of_continuousOn (hg.mono hs)
  refine Summable.of_nonneg_of_le (fun i => (P.sheet i).volumeTerm_nonneg _)
    (fun i => ?_) (P.finite.mul_left M)
  let Q := P.sheet i
  change Q.volumeTerm g ≤ M * Q.volumeTerm (fun _ => 1)
  rw [Piece.volumeTerm,Piece.volumeTerm,← integral_const_mul]
  apply integral_mono_ae (Q.volumeTerm_integrable (hv i))
    ((Q.volumeTerm_integrable Q.one).const_mul _)
  filter_upwards [ae_restrict_mem Q.compact.measurableSet] with z hz
  rw [abs_one,mul_one,← mul_assoc M,mul_comm M]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (show |g (Q.F z)| ≤ M from hM _ (hm i hz)) (abs_nonneg _)) (J_nonneg _)

end Series

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
