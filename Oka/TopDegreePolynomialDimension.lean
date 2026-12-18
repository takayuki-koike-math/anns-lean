module

public import Oka.TopDegreePolynomial
public import Oka.PrincipalPartsMultiplicity
public import Oka.FibreDimensionLocalRealization

/-! Reading the local dimension of the support of a higher direct image from cohomology of infinitesimal fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 140000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

open AnalyticDimension PrincipalParts LocalRank HilbertSamuel
variable (h : ProperSupport f.base M) (m : Coherent X.R M)
open scoped ENat
include h m

theorem thick_dimension (q : ℕ) (y : Y) (b : Bounded X.A (moduleSupport M ∩ Fiber f.base y) q) :
    HilbertSamuel.dimension (thickDimension f M q y) =
      localDim Y.A (moduleSupport ((image f q).obj M)) y := by
  rw [thick_actual h m q y b]
  exact absolute_dimension (on_support f h m q) y

theorem thick_multiplicity (q : ℕ) (y : Y) (b : Bounded X.A (moduleSupport M ∩ Fiber f.base y) q) :
    0 < HilbertSamuel.multiplicity (thickDimension f M q y) ↔
      Nontrivial ↥(Cohomology.group f M q y) := by
  rw [thick_actual h m q y b,multiplicity_pos (on_support f h m q)]
  exact nonvanishing h m b

theorem thick_dimension_bound (q : ℕ) (y : Y)
    (b : Bounded X.A (moduleSupport M ∩ Fiber f.base y) q)
    (t : Nontrivial ↥(Cohomology.group f M q y)) :
    ∃ x ∈ moduleSupport M, f.base x = y ∧
      (q : WithBot ℕ∞) = HilbertSamuel.dimension (relativeLength f M x) ∧
      HilbertSamuel.dimension (thickDimension f M q y) + q ≤
        HilbertSamuel.dimension (absoluteLength M x) := by
  obtain ⟨x,⟨a,l⟩,e,u⟩ := FibreDimension.local_support_realized h m
    ((nonvanishing h m b).mpr t)
  refine ⟨x,a,e,?_,?_⟩
  · rw [relative_dimension f m]
    have j : FibreDimension.fibreSet f x = Fiber f.base y := by
      unfold FibreDimension.fibreSet
      rw [e]
    apply le_antisymm l
    rw [j]
    exact b x ⟨a,e⟩
  rw [thick_dimension h m q y b,absolute_dimension m]
  exact u
end Oka.Grauert.AnalyticSpace.TopDegree
