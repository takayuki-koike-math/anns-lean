module

public import ANNS.ChapterIII.IdentityLiftDescent

/-! # ANNS III.2.71–72. Full open squares over the complement of the exceptional set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion
open Cartier Cartier.Pullback LocalEquation Fractions
open QuotientCoherence (germAt)
open scoped nonZeroDivisors
variable {I : DefiningIdeal R}

/-- An actual open section of any modification on the complement, covering its
whole preimage. -/
theorem off_square (a : Over π W) : Nonempty
    (Square (inclusion R (outside a.analytic)) (𝟙 _) π) := by
  obtain ⟨e,he⟩ := a.off
  let j := inclusion G (above π a.analytic)
  let b := inclusion R (outside a.analytic)
  have hj := OpenLift.incl_open G (above π a.analytic)
  have := iso_open e.symm
  refine ⟨⟨e.inv ≫ j,comp_open e.symm.hom j,?_,?_⟩⟩
  · rw [Category.assoc,show j ≫ π = e.hom ≫ b from he.symm,
      e.inv_hom_id_assoc,Category.id_comp]
  · rw [OpenLift.incl_range]
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact (e.inv.val.base z).property
    intro hy
    let t : (G.restrict (above π a.analytic)).space := ⟨y,hy⟩
    exact ⟨e.hom.val.base t,congrArg (fun g : G.restrict (above π a.analytic) ⟶ G =>
      g.val.base t) (e.hom_inv_id_assoc j)⟩

theorem id_off (h : IsComplexSpace R) (hw : AnalyticSubset R W)
    (he : I.support ⊆ W) :
    BlowsUp (extendIdeal (inclusion R (outside hw)) I) (𝟙 _) := by
  apply blowup_id (space_out (inclusion R (outside hw)) h)
  have hem : (extendIdeal (inclusion R (outside hw)) I).support = ∅ := by
    rw [extend_support]
    exact Set.eq_empty_iff_forall_notMem.mpr fun y hy => y.property (he hy)
  rw [unit_of_empty hem]
  exact unit_invertible _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
