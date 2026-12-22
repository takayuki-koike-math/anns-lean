module

public import ANNS.ChapterIII.IdentityCenter

/-! # ANNS III.2.71–72. A global inverse on the image of an atlas open immersion -/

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

/-- An atlas open immersion with coordinates on its entire source. -/
structure ChartMap (A : Atlas X) (B : Atlas Y) where
  e : OpenPartialHomeomorph X Y
  all : ∀ x, x ∈ e.source
  forward : A.Regular B e
  backward : ∀ y ∈ e.target, B.RegularAt A e.symm y

namespace ChartMap

theorem exists_of_open (i : A.object ⟶ B.object)
    [LocallyRingedSpace.IsOpenImmersion i.val] (p : X) :
    ∃ F : ChartMap A B, ∀ x : X, F.e x = i.val.base x := by
  let f : X → Y := i.val.base
  have h : Topology.IsOpenEmbedding f := embedding i
  let : Nonempty X := ⟨p⟩
  let e : OpenPartialHomeomorph X Y := h.toOpenPartialHomeomorph _
  have he : ∀ x : X, e x = i.val.base x := fun x => rfl
  have hs : ∀ x, x ∈ e.source := fun _ => trivial
  have hf : A.Regular B e := Atlas.regular_of_morphism i
  refine ⟨⟨e,hs,hf,?_⟩,he⟩
  let U : Opens Y := ⟨_,h.isOpen_range⟩
  let j := SmoothLocus.atlasInclusion B U
  have hr : range j.val.base ⊆ range i.val.base := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  let g := OpenLift.factor i j hr
  have hg : g ≫ i = j := OpenLift.factor_comp i j hr
  have eq (x : U) : e.symm x.val = Functions.base g x := by
    have hx : e (Functions.base g x) = x.val := map_comp g i hg x
    rw [← hx,e.left_inv (hs _)]
  intro y hy
  have hy' : y ∈ U := by
    exact ⟨e.symm y,e.right_inv hy⟩
  exact (Atlas.regular_open (A := B) (B := A) (p := ⟨y,hy'⟩)
    (F := e.symm) (s := Functions.base g) eq).mp ((regular_of_morphism g) _)

theorem injective (F : ChartMap A B) : Function.Injective F.e :=
  fun _ _ e => F.e.injOn (F.all _) (F.all _) e

theorem left (F : ChartMap A B) (x : X) : F.e.symm (F.e x) = x :=
  F.e.left_inv (F.all x)

end ChartMap

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.PointChart
