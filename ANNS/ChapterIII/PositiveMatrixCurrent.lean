module

public import ANNS.ChapterIII.DensityCriterion
public import ANNS.ChapterIII.VariableDensities
public import ANNS.ChapterIII.StrongPositive

/-! # ANNS III.1.6. End point p = 1 for arbitrary currents including singular ones -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 730000

namespace ANNS.ChapterIII.Bidegree.MeasureCoefficients

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open MeasureTheory Matrix Positivity OneOne
open scoped ComplexOrder ENNReal NNReal Matrix

variable {U : Opens (H n)} {μ ν : Measure (H n)} {f g : H n → ℂ}

variable {T : Matrix (Fin n) (Fin n) (Current U)} {D : H n → Mat n}

theorem PositiveLines.hermitian (ht : PositiveLines T) : HermitianCurrent T := by
  intro j k φ
  have he : matrixOf T (barTest φ) = (matrixOf T φ)ᴴ := by
    ext r s : 2
    rw [← polar_value (matrixOf T (barTest φ)) r s,← polar_value (matrixOf T φ)ᴴ r s]
    congr 1
    funext i
    rw [value_conjTranspose]
    exact (ht _).conjugate φ
  exact congrArg (fun A ↦ A k j) he

theorem PSDDensity.vectors (ht : PSDDensity T) : PositiveVectors T := by
  obtain ⟨μ,_,D,hd,hp⟩ := ht
  intro z hz
  apply (hd.quadratic hz).positive
  filter_upwards [hp] with x hx
  rw [value_eq_h]
  exact h_semidef hx _

theorem semipositive_iff_lines (hn : 1 ≤ n) :
    SemipositiveCurrent (Positivity.split hn) singleRow T ↔ PositiveLines T :=
  ⟨positiveLines_of_semipositive hn,fun h ↦ h.density.vectors.semipositive hn⟩

theorem semipositive_iff_psd (hn : 1 ≤ n) :
    SemipositiveCurrent (Positivity.split hn) singleRow T ↔ PSDDensity T :=
  ⟨fun h ↦ (positiveLines_of_semipositive hn h).density,fun h ↦ h.vectors.semipositive hn⟩

theorem semipositive_iff_vectors (hn : 1 ≤ n) :
    SemipositiveCurrent (Positivity.split hn) singleRow T ↔ PositiveVectors T :=
  ⟨fun h ↦ ((semipositive_iff_psd hn).mp h).vectors,fun h ↦ h.semipositive hn⟩

/-- Strong positivity in the sense of a measure with locally integrable coefficients
taking values in the cone of sums of positive decomposable forms almost everywhere. -/
def StrongDensity (T : Matrix (Fin n) (Fin n) (Current U)) : Prop :=
  ∃ μ : Measure (H n), IsFiniteMeasure μ ∧ ∃ D : H n → Mat n,
    MatrixDensity μ T D ∧ ∀ᵐ x ∂μ.restrict U, StrongAt 1 (ppForm singleRow (D x))

theorem remark_1_6_current_one (hn : 1 ≤ n) :
    StrongDensity T ↔ SemipositiveCurrent (Positivity.split hn) singleRow T := by
  constructor
  · rintro ⟨μ,_,D,hd,hp⟩ A hA
    apply (hd.wedge hn hA).positive
    filter_upwards [hp] with x hx
    apply (Positivity.lemma_1_7 (Positivity.split hn) singleRow (D x)).mpr _ (A x)
    exact (test_iff (Nat.add_sub_of_le hn) _ _).mp (hx.weak (Nat.add_sub_of_le hn))
  · intro h
    obtain ⟨μ,hfin,D,hd,hp⟩ := (semipositive_iff_psd hn).mp h
    exact ⟨μ,hfin,D,hd,hp.mono fun _ hx ↦ strong_of_psd hx⟩

end ANNS.ChapterIII.Bidegree.MeasureCoefficients
