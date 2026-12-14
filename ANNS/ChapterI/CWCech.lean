module

public import ANNS.ChapterI.CWGoodCover
public import ANNS.ChapterI.IntegralTriangulatedCech

/-! # I.7.24 — the CW zero-cell complex and ordinary singular cohomology
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter Topology.RelCWComplex
open scoped Classical
universe u v w

namespace ANNS.SimplicialStars.Cells.Structure

variable {X : Type u} [TopologicalSpace X] [CWComplex (univ : Set X)]
variable (T : Structure X)

variable [T2Space X]

theorem tuple_contractible (q : ℕ) (t : Fin (q+1) → Nodes X)
    (h : (⋂ i,T.U (t i)).Nonempty) : ContractibleSpace (⋂ i,T.U (t i)) := by
  let s : Finset (Nodes X) := Finset.univ.image t
  have he : (⋂ i,T.U (t i)) = (⋂ v ∈ s,T.U v) := by
    ext x
    simp [s]
  rw [he] at h ⊢
  exact T.contractible s (Finset.univ_nonempty.image t) h

def singularCechEquiv (G : Type w) [AddCommGroup G] (q : ℕ) :
    AlgebraicTopology.SingularCohomology X G q ≃ₗ[ℤ]
      Integral.CechComplexCoefficients.Cohomology T.U G q :=
  Integral.SmallSingular.goodOpenCoverOrdinaryCechEquiv X T.U T.isOpen_U
    (fun x ↦ mem_iUnion.mp (T.covers.symm ▸ mem_univ x)) G T.tuple_contractible q

end ANNS.SimplicialStars.Cells.Structure
