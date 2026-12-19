module

public import ANNS.ChapterI.CohomologyHausdorffRange
public import ANNS.ChapterI.TopologicalVectorSpaces
public import ANNS.ChapterI.NonnegativeCohomologyExactness

/-! # ANNS III.2.115. Cycles as a subspace, cohomology as the unreduced quotient -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

set_option maxHeartbeats 1000000
namespace ANNS.ChapterIII.DolbeaultQuotient
open NonnegativeCohomology Topology

variable {F : ℕ → Type} [∀ n, AddCommGroup (F n)] [∀ n, Module ℂ (F n)]
    [∀ n, TopologicalSpace (F n)]
    (D : ∀ n, F n →L[ℂ] F (n+1)) (h : ∀ n, (D (n+1)).comp (D n) = 0)

abbrev delta (j : ℕ) := (D j).toLinearMap

include h in
theorem square (j : ℕ) (x : F j) : delta D (j+1) (delta D j x) = 0 :=
  DFunLike.congr_fun (h j) x

abbrev Group (j : ℕ) := Cohomology (delta D) (square D h) j

variable [∀ n, T2Space (F n)]

theorem closed_cycles (j : ℕ) : IsClosed (cycles (delta D) j : Set (F j)) :=
  (D j).isClosed_ker

variable [∀ n, IsTopologicalAddGroup (F n)]

def quotient (j : ℕ) : cycles (delta D) j →L[ℂ] Group D h j :=
  (boundaries (delta D) (square D h) j).mkQL

omit [∀ n,T2Space (F n)] [∀ n,IsTopologicalAddGroup (F n)] in
theorem quotient_map (j : ℕ) : IsQuotientMap (quotient D h j) :=
  (boundaries (delta D) (square D h) j).isQuotientMap_mkQ

omit [∀ n,T2Space (F n)] in
theorem t2_iff (j : ℕ) :
    T2Space (Group D h j) ↔ IsClosed
      (boundaries (delta D) (square D h) j : Set (cycles (delta D) j)) :=
  ANNS.ChapterI.lemma_6_2_iii _

theorem t2_zero : T2Space (Group D h 0) :=
  (t2_iff D h 0).mpr (show IsClosed ({0} : Set (cycles (delta D) 0)) from isClosed_singleton)

theorem t2_succ (j : ℕ) :
    T2Space (Group D h (j+1)) ↔ IsClosed ((D j).range : Set (F (j+1))) := by
  constructor
  · intro he
    let : T2Space (TopologicalCohomology.Cohomology (D j) (D (j+1)) (h j)) := he
    exact TopologicalCohomology.range_closed_of_hausdorff (D j) (D (j+1)) (h j)
  · intro he
    apply (t2_iff D h (j+1)).mpr
    have e : (boundaries (delta D) (square D h) (j+1) : Set (cycles (delta D) (j+1))) =
        Subtype.val ⁻¹' ((D j).range : Set (F (j+1))) := by
      ext v
      exact ⟨fun ⟨x,hx⟩ ↦ ⟨x,congrArg Subtype.val hx⟩,fun ⟨x,hx⟩ ↦ ⟨x,Subtype.ext hx⟩⟩
    rw [e]
    exact he.preimage continuous_subtypeVal

end ANNS.ChapterIII.DolbeaultQuotient
