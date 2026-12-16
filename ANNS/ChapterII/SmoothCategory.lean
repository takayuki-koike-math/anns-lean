module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-! # ANNS II.3.28–29. Smooth manifolds with varying model spaces -/

@[expose] public section
noncomputable section

open CategoryTheory Manifold TopologicalSpace

open scoped ContDiff

namespace ANNS.ChapterII

universe u

/-- Finite-dimensional Hausdorff second-countable real manifolds without boundary. -/
structure SmoothMfd where
  model : Type u
  carrier : Type u
  [normed : NormedAddCommGroup model]
  [vector : NormedSpace ℝ model]
  [finite : FiniteDimensional ℝ model]
  [topology : TopologicalSpace carrier]
  [hausdorff : T2Space carrier]
  [countable : SecondCountableTopology carrier]
  [charts : ChartedSpace model carrier]
  [smooth : IsManifold 𝓘(ℝ,model) ∞ carrier]

namespace SmoothMfd

attribute [instance] normed vector finite topology hausdorff countable charts smooth

def Hom (X Y : SmoothMfd.{u}) :=
  {f : X.carrier → Y.carrier // ContMDiff 𝓘(ℝ,X.model) 𝓘(ℝ,Y.model) ∞ f}

instance : Category SmoothMfd.{u} where
  Hom := Hom
  id X := ⟨id,contMDiff_id⟩
  comp f g := ⟨g.val ∘ f.val,g.property.comp f.property⟩

variable {X Y Z : SmoothMfd.{u}}

def apply (f : X ⟶ Y) (x : X.carrier) : Y.carrier := f.val x

theorem comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.carrier) :
    apply (f ≫ g) x = apply g (apply f x) := rfl

theorem ext {f g : X ⟶ Y} (h : ∀ x, apply f x = apply g x) : f = g :=
  Subtype.ext (funext h)

theorem smooth_apply (f : X ⟶ Y) :
    ContMDiff 𝓘(ℝ,X.model) 𝓘(ℝ,Y.model) ∞ (apply f) := f.property

def ofSpace (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [SecondCountableTopology E] : SmoothMfd.{u} where
  model := E
  carrier := E

def constant (X : SmoothMfd.{u}) {Y : SmoothMfd.{u}} (p : Y.carrier) : X ⟶ Y :=
  ⟨fun _ ↦ p,contMDiff_const⟩

end SmoothMfd

end ANNS.ChapterII
