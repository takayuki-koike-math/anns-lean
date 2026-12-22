module

public import ANNS.ChapterIII.IdentityPointInverse

/-! # ANNS III.2.71–72. The point blow-up on the source is a full open submanifold -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.PointChart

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
open Atlas PointBlowup ComplexTangent
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    {A : Atlas X} {B : Atlas Y} {p : X}
namespace ChartMap
variable (F : ChartMap A B) (c : Center A p n)
variable [T1Space X] [T1Space Y]

abbrev window : Opens (F.pushCenter c).space := ⟨range (F.up c),F.open_up c⟩

def equivalence : c.space ≃ F.window c where
  toFun z := ⟨F.up c z,mem_range_self z⟩
  invFun y := F.down c y.val
  left_inv := F.down_up c
  right_inv y := by
    apply Subtype.ext
    change F.up c (F.down c y.val) = y.val
    obtain ⟨z,hz⟩ := y.property
    rw [← hz,F.down_up]

def biholo : c.atlas.Biholo ((F.pushCenter c).atlas.openAtlas (F.window c)) where
  e := F.equivalence c
  hol z := (into_open (s := F.up c) (fun _ => rfl)).mpr (F.up_regular c z)
  inv y := by
    apply (regular_open (F := F.down c) (fun _ => rfl)).mpr
    obtain ⟨z,hz⟩ := y.property
    rw [← hz]
    exact F.down_regular c z

def induced : c.atlas.object ⟶ (F.pushCenter c).atlas.object :=
  (F.biholo c).toIso.hom ≫ SmoothLocus.atlasInclusion _ (F.window c)

theorem induced_open : LocallyRingedSpace.IsOpenImmersion (F.induced c).val := by
  have := iso_open (F.biholo c).toIso
  exact comp_open _ _

theorem induced_square (i : A.object ⟶ B.object) (he : ∀ x : X, F.e x = i.val.base x) :
    Nonempty (Square i c.morphism (F.pushCenter c).morphism) := by
  refine ⟨⟨F.induced c,F.induced_open c,?_,?_⟩⟩
  · apply Functions.morphism_ext
    exact TopCat.ext fun z => (F.up_proj c z).trans (he _)
  · ext y
    change y ∈ range (F.up c) ↔ (F.pushCenter c).proj y ∈ range i.val.base
    rw [F.range_up,mem_preimage]
    constructor
    · intro hy
      exact ⟨_,(he _).symm.trans (F.e.right_inv hy)⟩
    · rintro ⟨x,hx⟩
      rw [← hx,← he]
      exact F.e.map_source (F.all x)

end ChartMap

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.PointChart
