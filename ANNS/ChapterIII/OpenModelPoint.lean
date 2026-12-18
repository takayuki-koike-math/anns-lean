module

public import ANNS.ChapterIII.TransportModeledAt
public import ANNS.ChapterIII.ComplexOpen
public import ANNS.ChapterIII.ManifoldDimension

/-! # ANNS III.2.44. Manifold dimension at a point is invariant under open immersions -/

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

open LocRingSpC

variable {S : LocRingSpC}

def overlap (i : R ⟶ T) (j : S ⟶ T) [LocallyRingedSpace.IsOpenImmersion j.val] :
    Opens R.space := (Opens.map i.val.base).obj (OpenLift.image j)

abbrev enter (i : R ⟶ T) (j : S ⟶ T) [LocallyRingedSpace.IsOpenImmersion j.val] :=
  inclusion R (overlap i j) ≫ i

theorem enter_open (i : R ⟶ T) (j : S ⟶ T) [LocallyRingedSpace.IsOpenImmersion i.val]
    [LocallyRingedSpace.IsOpenImmersion j.val] :
    LocallyRingedSpace.IsOpenImmersion (enter i j).val := by
  change LocallyRingedSpace.IsOpenImmersion ((inclusion R (overlap i j)).val ≫ i.val)
  have := OpenLift.incl_open R (overlap i j)
  infer_instance

theorem overlap_range (i : R ⟶ T) (j : S ⟶ T) [LocallyRingedSpace.IsOpenImmersion i.val]
    [LocallyRingedSpace.IsOpenImmersion j.val] :
    range (enter i j).val.base = range (enter j i).val.base := by
  ext z
  constructor
  · rintro ⟨⟨x,⟨y,hy⟩⟩,rfl⟩
    exact ⟨⟨y,x,hy.symm⟩,hy⟩
  rintro ⟨⟨y,⟨x,hx⟩⟩,rfl⟩
  exact ⟨⟨x,y,hx.symm⟩,hx⟩

theorem ModeledAt.of_open (i : R ⟶ T) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : ModeledAt T (i.val.base x) n) : ModeledAt R x n := by
  obtain ⟨a,rfl⟩ := h.patch
  let U := overlap i a.i
  let V := overlap a.i i
  have := enter_open i a.i
  have := enter_open a.i i
  let e := sameRange (enter i a.i) (enter a.i i) (overlap_range i a.i)
  let p : U := ⟨x,a.center,a.atCenter⟩
  let y := e.hom.val.base p
  have := OpenLift.incl_open (model a.V) V
  obtain ⟨k,hk⟩ := ((example_2_3_domain a.V).chart.restrict V) y
  have he := (hk.open_image (inclusion (model a.V) V)).unique (model_pure a.V _)
  have hp : ModeledAt (R.restrict U) p a.dim := by
    rw [← he]
    exact hk.ofIsoAt e.symm (congrArg (fun f : R.restrict U ⟶ R.restrict U ↦ f.val.base p)
      e.hom_inv_id)
  have := OpenLift.incl_open R U
  exact hp.open_image (inclusion R U)

theorem ModeledAt.open_iff (i : R ⟶ T) [LocallyRingedSpace.IsOpenImmersion i.val] :
    ModeledAt T (i.val.base x) n ↔ ModeledAt R x n :=
  ⟨of_open i,fun h ↦ h.open_image i⟩

end ANNS.ChapterIII.ComplexGeometry
