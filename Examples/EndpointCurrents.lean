import ANNS.ChapterIII.EndpointCurrents

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.OneOne
open ANNS.ChapterIII.Bidegree.MeasureCoefficients
open TopologicalSpace MeasureTheory
open scoped Matrix ComplexOrder

variable {n : ℕ} {U : Opens (H n)} {T : Matrix (Fin n) (Fin n) (Current U)}
    {S : Bidegree.Field (Current U) n}

example (hn : 1 ≤ n) (ht : PositiveLines T) :
    SemipositiveCurrent (Positivity.split hn) singleRow T :=
  (semipositive_iff_lines hn).mpr ht

example (hn : 1 ≤ n) (ht : SemipositiveCurrent (Positivity.split hn) singleRow T) :
    ∃ μ : Measure (H n), IsFiniteMeasure μ ∧ ∃ D : H n → Mat n, MatrixDensity μ T D ∧
      ∀ᵐ x ∂μ.restrict U, (D x).PosSemidef :=
  (semipositive_iff_psd hn).mp ht

example (hn : 1 ≤ n) {x : H n} (hx : x ∈ U) :
    SemipositiveCurrent (Positivity.split hn) singleRow
      (regularMatrix (Measure.dirac x) U (fun _ ↦ (1 : Mat n))) :=
  (dirac_iff hn hx _).mpr Matrix.PosSemidef.one

example (hn : 1 ≤ n) (h : S ∈ forms (Current U) n 1 1) (hp : NonnegativeTests (n-1) S) :
    StrongDensity (oneline S) := (oneline_iff hn h).mp hp

example (hn : 1 ≤ n) (h : S ∈ forms (Current U) n 1 1) (hp : NonnegativeTests (n-1) S) :
    barField (barCurrent U) S = S := oneline_real hn h hp

example (h : S ∈ forms (Current U) n n n) :
    StrongTop S ↔ NonnegativeTests 0 S := remark_1_6_current_top h

example (h : S ∈ forms (Current U) n n n) (hp : NonnegativeTests 0 S) :
    IsPositiveMeasure U (component (M := Current U) (density n) S) := (top_measure_iff h).mp hp
