module

public import ANNS.ChapterIII.ThickIrreducible
public import ANNS.ChapterIII.DimensionReduction

/-! # ANNS III.2.47. An irredundant pair gives all local branches and computes local dimension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Branches

variable {P Q Z : SetGerm R x} {I J : Ideal (LocalRing R x)}

structure Two (P Q : SetGerm R x) : Prop where
  first : Irreducible R x P
  second : Irreducible R x Q
  left : ¬ P ≤ Q
  right : ¬ Q ≤ P
  cover : P ⊔ Q = ⊤

namespace Two

theorem exact_pair (t : Two P Q) (h : IsComplexSpace R) :
    components h (analytic_top h x) = {P,Q} := by
  symm
  apply uniqueness
  · simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro _ (rfl|rfl)
    · exact t.first
    exact t.second
  · simp only [Finset.sup_insert,Finset.sup_singleton,id_eq,t.cover]
  unfold Irredundant
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rintro _ (rfl|rfl) _ (rfl|rfl) he
  · rfl
  · exact (t.left he).elim
  · exact (t.right he).elim
  rfl

theorem iff_component (t : Two P Q) (h : IsComplexSpace R) :
    Component R x ⊤ Z ↔ Z = P ∨ Z = Q := by
  rw [← mem_components h (analytic_top h x),t.exact_pair h,Finset.mem_insert,Finset.mem_singleton]

theorem card (t : Two P Q) (h : IsComplexSpace R) :
    (components h (analytic_top h x)).card = 2 := by
  rw [t.exact_pair h,Finset.card_pair (show P ≠ Q from fun he ↦ t.left he.le)]

theorem reducible (t : Two P Q) : ¬ IrreducibleAt R x := by
  intro hi
  rcases hi.2.2 P Q t.first.1 t.second.1 t.cover.symm with e|e
  · exact t.right (le_top.trans_eq e)
  exact t.left (le_top.trans_eq e)

theorem singular (t : Two P Q) (h : IsComplexSpace R) : SingularAt R x :=
  fun hm ↦ t.reducible (at_smooth h hm)

theorem dimension (t : Two P Q) (h : IsComplexSpace R) :
    Dimension.localDim R x = max (Dimension.ofGerm R x P) (Dimension.ofGerm R x Q) := by
  have he := Dimension.component_max h x
  obtain ⟨Z,hz,e⟩ := he.1
  refine le_antisymm ?_ (max_le (he.2 ⟨P,(t.iff_component h).mpr (.inl rfl),rfl⟩)
    (he.2 ⟨Q,(t.iff_component h).mpr (.inr rfl),rfl⟩))
  rw [← e]
  rcases (t.iff_component h).mp hz with rfl|rfl
  · exact le_max_left _ _
  exact le_max_right _ _

end Two

end Branches

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
