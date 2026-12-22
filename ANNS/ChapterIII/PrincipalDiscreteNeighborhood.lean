module

public import ANNS.ChapterIII.PrincipalDiscreteFinite

/-! # ANNS III.2.71–72. A neighborhood containing exactly the relevant points -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
open Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.VanishingOrder IsLocalRing ComplexTangent
open PointBlowup
open QuotientCoherence (germAt)
open scoped ENat nonZeroDivisors
variable {n m k : ℕ} {I : DefiningIdeal R} {x : R.space}
open IdentityGluing
open Crossings LocalCoordinates
variable {W Z : Set R.space} {π : T ⟶ R} {ρ : S ⟶ T}

/-- Isolation is only required for points on the given compact set. -/
def IsolatedAlong (W K : Set R.space) : Prop :=
  ∀ x ∈ K ∩ W, ∃ V, IsOpen V ∧ V ∩ W = {x}

variable {K : Set R.space}

theorem isolated_along (ha : _root_.IsDiscrete W) (K : Set R.space) :
    IsolatedAlong (R := R) W K :=
  fun x hx => isDiscrete_iff_forall_mem_exists_isOpen.mp ha x hx.2

theorem finite_along (hw : IsClosed W) (hc : IsCompact K) (a : IsolatedAlong (R := R) W K) :
    (K ∩ W).Finite := by
  apply (hc.inter_right hw).finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  obtain ⟨V,hv,he⟩ := a x hx
  refine ⟨V,hv,subset_antisymm (fun y hy => he.le ⟨hy.1,hy.2.2⟩) ?_⟩
  exact singleton_subset_iff.mpr ⟨(he.ge (mem_singleton x)).1,hx⟩

theorem exact_neighborhood (hw : IsClosed W) (a : IsolatedAlong (R := R) W K) :
    ∃ U : Opens R.space, K ⊆ U ∧ (U : Set R.space) ∩ W = K ∩ W := by
  let U : Opens R.space := ⟨interior (Wᶜ ∪ K),isOpen_interior⟩
  have hu : K ⊆ U := by
    intro x hx
    by_cases hy : x ∈ W
    · obtain ⟨V,hv,he⟩ := a x ⟨hx,hy⟩
      apply mem_interior_iff_mem_nhds.mpr
      apply mem_of_superset (hv.mem_nhds (he.ge (mem_singleton x)).1)
      intro y h
      by_cases hz : y ∈ W
      · have e : y = x := he.le ⟨h,hz⟩
        exact Or.inr (e.symm ▸ hx)
      exact Or.inl hz
    exact mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (hw.isOpen_compl.mem_nhds hy) subset_union_left)
  refine ⟨U,hu,subset_antisymm ?_ (inter_subset_inter hu subset_rfl)⟩
  intro y hy
  exact ⟨(interior_subset hy.1).resolve_left (fun k => k hy.2),hy.2⟩

theorem restrict_bij (U : Opens R.space) (I : DefiningIdeal R) :
    BijOn (inclusion R U).val.base (Resolution.restrict I U).support
      ((U : Set R.space) ∩ I.support) := by
  rw [restrict_support]
  exact ⟨fun x hx => ⟨x.property,hx⟩,(embedding _).injective.injOn,
    fun x hx => ⟨⟨x,hx.1⟩,hx.2,rfl⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal
