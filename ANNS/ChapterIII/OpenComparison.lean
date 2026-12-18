module

public import ANNS.ChapterIII.OpenModelPoint
public import ANNS.ChapterIII.SpaceZeroSets

/-! # ANNS III.2.69. Coordinate-free comparison of restricted open subspaces by a commuting isomorphism. -/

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

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

variable {i : S ⟶ R} {j : T ⟶ R}

theorem comp_open (u : S ⟶ T) (v : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion u.val]
    [LocallyRingedSpace.IsOpenImmersion v.val] :
    LocallyRingedSpace.IsOpenImmersion (u ≫ v).val :=
  inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (u.val ≫ v.val))

theorem iso_open (e : S ≅ T) : LocallyRingedSpace.IsOpenImmersion e.hom.val :=
  inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (LocRingSpC.forget.mapIso e).hom)

theorem compare_open (i : S ⟶ R) (j : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion j.val]
    (h : range i.val.base = range j.val.base) : ∃ e : S ≅ T, e.hom ≫ j = i := by
  exact ⟨sameRange i j h,Subtype.ext (LocallyRingedSpace.IsOpenImmersion.lift_fac j.val i.val h.le)⟩

theorem sub_open (i : S ⟶ R) (j : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion j.val]
    (h : range i.val.base ⊆ range j.val.base) :
    ∃ l : S ⟶ T, LocallyRingedSpace.IsOpenImmersion l.val ∧ l ≫ j = i := by
  have := enter_open j i
  have e : range i.val.base = range (enter j i).val.base := by
    rw [← overlap_range]
    ext p
    exact ⟨fun ⟨z,hz⟩ ↦ ⟨⟨z,h ⟨z,rfl⟩⟩,hz⟩,fun ⟨z,hz⟩ ↦ ⟨z.val,hz⟩⟩
  obtain ⟨u,hu⟩ := compare_open i (enter j i) e
  have := iso_open u
  exact ⟨u.hom ≫ inclusion T (overlap j i),comp_open _ _,(Category.assoc _ _ _).trans hu⟩

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
