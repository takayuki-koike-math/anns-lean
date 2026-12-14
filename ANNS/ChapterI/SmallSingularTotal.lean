module

public import ANNS.ChapterI.SmallSingularColumns
public import ANNS.ChapterI.CechSimplicialGlobalEdge

/-! # Good-cover comparison through the actual singular total complex

Both edge comparisons are proved. The horizontal edge is the actual
small singular complex, whose separate subdivision comparison with
all singular chains is not assumed here.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory

namespace ANNS.SmallSingular

universe u v w
variable (X : Type u) [TopologicalSpace X] {κ : Type v} (U : κ → Set X)
    (F : Type w) [AddCommGroup F] [Module ℂ F]
    (hU : ∀ q (t : Fin (q+1) → κ),(⋂ i,U (t i)).Nonempty → ContractibleSpace (⋂ i,U (t i)))

include hU in
theorem signedDiagram_columns : (CechSimplicial.signedDiagram (inSubset X ∘ U) F).ColumnsExact := by
  intro p q x hx
  change (-1 : ℂ)^p • CechSimplicial.differential (inSubset X ∘ U) F (q+1) p x=0 at hx
  have hclosed : CechSimplicial.differential (inSubset X ∘ U) F (q+1) p x=0 :=
    (smul_eq_zero.mp hx).resolve_left (by simp)
  obtain ⟨b,hb⟩ := column_primitive X U F p (hU p) q x hclosed
  refine ⟨(-1 : ℂ)^p • b,?_⟩
  change (-1 : ℂ)^p • CechSimplicial.differential (inSubset X ∘ U) F q p ((-1 : ℂ)^p • b)=x
  rw [map_smul,hb,smul_smul,← mul_pow]
  simp

def goodCoverEdgeComparison (n : ℕ) :
    (CechSimplicial.signedDiagram (inSubset X ∘ U) F).edge.Cohomology
      (CechSimplicial.signedDiagram (inSubset X ∘ U) F).d_square n ≃ₗ[ℂ]
    (CechSimplicial.signedDiagram (inSubset X ∘ U) F).transpose.edge.Cohomology
      (CechSimplicial.signedDiagram (inSubset X ∘ U) F).transpose.d_square n :=
  (CechSimplicial.signedDiagram (inSubset X ∘ U) F).edgeEquiv
    (signedDiagram_columns X U F hU) (CechSimplicial.signedDiagram_rows (inSubset X ∘ U) F) n

def goodCoverSmallEdgeEquiv (n : ℕ) :
    SimplicialCochains.Cohomology (cover X U : SSet) F n ≃ₗ[ℂ]
      (CechSimplicial.signedDiagram (inSubset X ∘ U) F).edge.Cohomology
        (CechSimplicial.signedDiagram (inSubset X ∘ U) F).d_square n :=
  (CechSimplicial.unionGradedCohomologyEquiv (inSubset X ∘ U) F n).trans
    (goodCoverEdgeComparison X U F hU n).symm

theorem goodCoverEdgeComparison_via_total (n : ℕ)
    (z : (CechSimplicial.signedDiagram (inSubset X ∘ U) F).edge.Cohomology
      (CechSimplicial.signedDiagram (inSubset X ∘ U) F).d_square n) :
    (CechSimplicial.signedDiagram (inSubset X ∘ U) F).oppositeEdgeComparison n
        (goodCoverEdgeComparison X U F hU n z)=
      (CechSimplicial.signedDiagram (inSubset X ∘ U) F).edgeComparison n z :=
  (CechSimplicial.signedDiagram (inSubset X ∘ U) F).edgeEquiv_via_total
    (signedDiagram_columns X U F hU) (CechSimplicial.signedDiagram_rows (inSubset X ∘ U) F) n z

end ANNS.SmallSingular
