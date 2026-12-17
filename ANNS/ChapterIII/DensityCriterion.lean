module

public import ANNS.ChapterIII.MatrixDensities
public import ANNS.ChapterIII.PolarDensities

/-! # ANNS III.1.6. One finite measure and simultaneous positivity for all directions -/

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

/-- μ can depend on the current. No regularity of D beyond local integrability is used. -/
def PSDDensity (T : Matrix (Fin n) (Fin n) (Current U)) : Prop :=
  ∃ μ : Measure (H n), IsFiniteMeasure μ ∧ ∃ D : H n → Mat n,
    MatrixDensity μ T D ∧ ∀ᵐ x ∂μ.restrict U, (D x).PosSemidef

theorem all_directions {a : ℕ → H n} (ha : DenseRange a)
    (h : ∀ m, ∀ᵐ x ∂μ.restrict U, 0 ≤ value (D x) (a m)) :
    ∀ᵐ x ∂μ.restrict U, (D x).PosSemidef := by
  filter_upwards [ae_all_iff.mpr h] with x hx
  apply psd_of_values
  intro v
  refine ha.induction_on v ?_ hx
  exact isClosed_le continuous_const (show Continuous (value (D x)) by unfold value; fun_prop)

/-- The dense sequence and the finitely many polarizing directions use a single μ.
The simultaneous exceptional set is a countable union, independent of the test vector. -/
theorem PositiveLines.density (ht : PositiveLines T) : PSDDensity T := by
  let a := denseSeq (H n)
  let z : ℕ ⊕ Fin n × Fin n × Fin 4 → H n :=
    Sum.elim a fun ⟨i,j,t⟩ ↦ polarVec i j t
  obtain ⟨μ,hfin,g,hg,hpos⟩ := common_densities (fun i ↦ ht (z i))
  let D : H n → Mat n := fun x ↦ Matrix.of fun i j ↦
    polar fun t ↦ g (.inr (i,j,t)) x
  have hd : MatrixDensity μ T D := by
    intro i j
    apply (Represents.polarize (fun t ↦ hg (.inr (i,j,t)))).left_congr
    exact fun φ ↦ (polar_value (matrixOf T φ) i j).symm
  refine ⟨μ,hfin,D,hd,all_directions (denseRange_denseSeq (H n)) ?_⟩
  intro m
  filter_upwards [(hd.line (a m)).unique (hg (.inl m))] with x hx
  exact le_trans (hpos _ x) (ge_of_eq hx)

end ANNS.ChapterIII.Bidegree.MeasureCoefficients
