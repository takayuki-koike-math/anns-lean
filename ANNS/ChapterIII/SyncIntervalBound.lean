module

public import ANNS.ChapterIII.SyncStableOutside

/-! # ANNS III.2.71–72. A uniform length bound on arbitrary intermediate spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.Coherence OpenRestriction PointPrincipal Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion


open LocalBlowups
variable {R S T G J L M N P Q : LocRingSpC} {Z K : Set R.space}
    {π : T ⟶ R} {σ : S ⟶ R} {i : G ⟶ R} {q : J ⟶ G} {p : N ⟶ J} {r : M ⟶ N}
    {a : OrderedBlowups π Z} {U : Opens R.space} {t : ℚ} {l : List ℚ}
    {B C E : LowerSet ℚ}
variable {V W : Opens R.space} {x : R.space} {F : ℚ → Set R.space}

namespace OrderedBlowups

/-- Upper bound at a compact of an intermediate space. The testing open
need not be a full inverse image from the original base, nor be relatively
compact itself. Only its exceptional part has to lie in the compact. -/
theorem interval_bound (a : OrderedBlowups π Z) (b : B ≤ C)
    {L : Set (a.level B).obj.space} (c : IsCompact L) :
    LocalBlowups.Bound (a.map b) ((a.level B).proj.val.base ⁻¹' Z) L
      (betweenLabels B C (a.meeting ((a.level B).proj.val.base '' L))).ncard := by
  let K := (a.level B).proj.val.base '' L
  have g : IsCompact K := c.image (a.level B).proj.val.base.hom.continuous
  obtain ⟨U,k,v,w,e⟩ := a.full_window g
  obtain ⟨J,q,⟨d⟩⟩ := inverse_image (inclusion R U) (a.level B).proj
  obtain ⟨N,p,⟨f⟩⟩ := inverse_image d.lift (a.map b)
  have s := a.interval_steps b d f (OpenLift.incl_range _ _) (by
    rw [OpenLift.incl_range,w]
    exact between_finite (a.finite K g))
  rw [e] at s
  intro P M i hi ρ z u
  obtain ⟨j,hj,t⟩ := sub_open i d.lift (covered_by_full k v d u)
  obtain ⟨r⟩ := LocalBlowups.inside f z t
  have x := steps_on_square r (OpenRestriction.modification f (a.modification b)) s
  rw [← t]
  exact x

theorem interval_factored (a : OrderedBlowups π Z) (b : B ≤ C) :
    ModificationByCenters (a.map b) ((a.level B).proj.val.base ⁻¹' Z) :=
  ⟨a.modification b,fun _ c => ⟨_,a.interval_bound b c⟩⟩

theorem factor_bound (a : OrderedBlowups π Z) (c : IsCompact K) :
    LocalBlowups.Bound π Z K (a.meeting K).ncard := by
  obtain ⟨U,k,v,w,e⟩ := a.full_window c
  intro G J i hi q d r
  let V : Opens R.space := ⟨_,(embedding i).isOpen_range⟩
  have u : V ≤ U := by
    intro y hy
    by_cases h : y ∈ Z
    · exact k (r ⟨hy,h⟩)
    exact v h
  have f : (a.active (range i.val.base)).Finite :=
    (a.finite K c).subset ((a.active_mono (show (V : Set R.space) ⊆ U from u)).trans w.le)
  refine ⟨_,?_,a.steps_of_changes d (U := V) rfl f⟩
  exact Set.ncard_le_ncard ((a.changes_mono u).trans e.le) (a.meeting_finite c)

theorem by_centers (a : OrderedBlowups π Z) : ModificationByCenters π Z :=
  ⟨a.target,fun _ c => ⟨_,a.factor_bound c⟩⟩

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
