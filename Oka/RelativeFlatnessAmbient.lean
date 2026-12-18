module

public import Oka.RelativeFlatnessMeagre
public import Oka.DepthTotal

/-! Meagreness over a base with regular parameters via the graph construction. Open charts on the source suffice. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.RelativeFlatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk StalkRing StalkModule Forster Presentation Depth RegularSequence AnalyticDimension FibreDimension
open scoped ENat
variable {X Y Z W : AnalyticSpace} {x : X} {y : Y} {f : X ⟶ Y}
variable {M L N K : SheafOfModules.{0} X.R} {n d k : ℕ} {U V : Opens X}
variable {I J : Type} [Fintype I] [Fintype J]
attribute [local instance] StalkModule.structureAt
variable {r : ℕ} {s : Fin r → Y.A.Global}

theorem RegularAt.total (a : RegularAt f n x)
    (t : HasParameters (Y.LocalRing (f.base x)) r) :
    HasParameters (X.LocalRing x) (r+n) := by
  let _ := sliceLocal f x
  let _ := (f.stalkMap x).toAlgebra
  let _ : Module.Flat (Y.LocalRing (f.base x)) (X.LocalRing x) := a.1
  exact a.closed.total t

theorem meagre_of_charts (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (s : Fin r → Y.A.Global)
    (h : ∀ x : X, ∃ U : Opens X, x ∈ U ∧
      IsMeagre (Y.A.tuple s '' badBase (OpenPart.inclusion U ≫ f) (Open.restrict U M))) :
    IsMeagre (Y.A.tuple s '' badBase f M) := by
  rw [bad_image,image_image]
  apply meagre_of_local
  intro x
  obtain ⟨U,u,b⟩ := h x
  rw [bad_image,open_nonflat] at b
  refine ⟨U,U.isOpen.mem_nhds u,IsMeagre.mono ?_ b⟩
  rintro _ ⟨z,⟨v,t⟩,rfl⟩
  exact ⟨f.base z,⟨(⟨z,v⟩ : U),t,rfl⟩,rfl⟩

theorem ambient_meagre (m : Coherent X.R M) (s : Fin r → Y.A.Global)
    (c : ∀ y : Y, HasParameters (Y.LocalRing y) r) (a : ∀ x : X, RegularAt f n x) :
    IsMeagre (Y.A.tuple s '' badBase f M) := by
  apply meagre_of_charts
  intro x
  obtain ⟨U,_,u,H⟩ := X.atlas x ⊤ trivial
  have l : ∀ w, RegularAt (OpenPart.inclusion U ≫ f) n w :=
    fun w => RegularAt.open_source (OpenPart.immersion U) (a _)
  exact ⟨U,u,stein_meagre (f := OpenPart.inclusion U ≫ f) H (Open.coherent U m) s l (fun w => (l w).total (c _))⟩

theorem embeddable_meagre (h : Coordinates.Embeddable X) (f : X ⟶ Y)
    (m : Coherent X.R M) (s : Fin r → Y.A.Global)
    (c : ∀ y : Y, HasParameters (Y.LocalRing y) r) :
    IsMeagre (Y.A.tuple s '' badBase f M) := by
  obtain ⟨I,i,V,j,b⟩ := h
  obtain ⟨U,l,g,rfl⟩ := graph_factor b f
  let p := OpenPart.inclusion U ≫ ProductPatch.right (OpenPart.space V) Y
  have a : ∀ w, RegularAt p (Fintype.card I) w :=
    fun w => RegularAt.open_source (OpenPart.immersion U)
      (product_regular (ProductPatch.product _ _) (chart_parameters _))
  have e := ambient_meagre (Split.direct_coherent m l g.proper) s c a
  rw [bad_image,finite_nonflat l p M (UnitMap.finite_of_injective l g.proper g.closed.injective),
    image_image,image_image] at e
  rw [bad_image,image_image]
  exact e

theorem meagre (f : X ⟶ Y) (m : Coherent X.R M) (s : Fin r → Y.A.Global)
    (c : ∀ y : Y, HasParameters (Y.LocalRing y) r) :
    IsMeagre (Y.A.tuple s '' badBase f M) := by
  apply meagre_of_charts
  intro x
  obtain ⟨U,hx,t⟩ := Coordinates.locally_embeddable x
  exact ⟨U,hx,embeddable_meagre t _ (Open.coherent U m) s c⟩
end Oka.Grauert.AnalyticSpace.RelativeFlatness
