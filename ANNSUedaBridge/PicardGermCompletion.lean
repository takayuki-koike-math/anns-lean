module

public import ANNSUedaBridge.PicardNeighborhoodIso

/-! # ANNS IV.6.9. Completion on units, and on classes represented on neighborhoods -/

@[expose] public section
noncomputable section
namespace ANNS.ChapterIV.JetTopology.ComparisonLine.AlongCenter

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open OrderedCech OrderedCech.Comparison
open ANNS.ChapterIV.SteinLimit
open FormalPrinciple.Change
open Function Set
open scoped Classical
attribute [local instance] has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 5300
set_option Elab.async false

open FramePullback
open FormalSpace (object ambient inclusionMap)
variable (A : ANM)

/-- The map from convergent ambient units to units in the formal structure sheaf.
The underlying map sends a section to the compatible family of its finite jets. -/
abbrev completedUnits :
    germs A.X A.support ⟶ Descent.units (object A.I).space.toRingedSpace :=
  unitComparison (ambient A.I)

/-- Completion of Picard classes, defined without choosing a representative. -/
def rho : neighborhoodPic A →+ Pic (object A.I) :=
  (derived (object A.I).space.toRingedSpace).symm.toAddMonoidHom.comp
    ((Sheaf.H.map (completedUnits A) 1).comp (traceHom A.complex (center_range A)))

theorem rho_derived (p : neighborhoodPic A) :
    derived (object A.I).space.toRingedSpace (rho A p) =
      Sheaf.H.map (completedUnits A) 1 (traceHom A.complex (center_range A) p) :=
  (derived (object A.I).space.toRingedSpace).apply_symm_apply _

/-- The cohomological description of (305) under (304). -/
theorem equation_305 (k : IsCompact A.support) (p : neighborhoodPic A) :
    derived (object A.I).space.toRingedSpace (rho A p) =
      Sheaf.H.map (completedUnits A) 1 (equation_304 A k p) :=
  rho_derived A p

variable {V : Opens A.X.space}

/-- The formal neighborhood maps to every open neighborhood of its center. -/
def formalOver (h : A.support ⊆ (V : Set A.X.space)) :
    object A.I ⟶ A.X.restrict V :=
  core (inclusionMap A.I) (by
    rintro _ ⟨y,rfl⟩
    exact h y.property)

theorem formalOver_comp (h : A.support ⊆ (V : Set A.X.space)) :
    formalOver A h ≫ A.X.inclusion V = inclusionMap A.I :=
  core_comp _ _

theorem formalOver_base (h : A.support ⊆ (V : Set A.X.space)) :
    (under (formalOver A h)).hom.base =
      inner (X := A.X.space.toTopCat) (Z := A.support) (D := V) h := by
  apply TopCat.ext
  intro y
  apply Subtype.ext
  exact congrArg (fun g : object A.I ⟶ A.X => g.val.base y) (formalOver_comp A h)

/-- A representative on any neighborhood goes to its pullback along the
formal inclusion. This description verifies compatibility with shrinking. -/
theorem rho_germ (h : A.support ⊆ (V : Set A.X.space)) (p : Class (R := A.X) V) :
    rho A (germ ((center_range A).le.trans h) p) = pull (formalOver A h) p := by
  obtain ⟨x,rfl⟩ := (fromOpenH A.complex V).surjective p
  apply (derived (object A.I).space.toRingedSpace).injective
  rw [rho_derived,traceHom_fromOpenH,pull,derived_natural,fromOpenH_apply]
  have q := units_comp (under (formalOver A h)) (under (A.X.inclusion V))
    (ambient A.I) (congrArg under (formalOver_comp A h))
  exact (restrict_along (X := A.X.space.toTopCat) (Z := A.support)
    (D := V) (V := V) h (Set.Subset.refl _) (onUnits (under (A.X.inclusion V)))
    (onUnits (ambient A.I)) (formalOver_base A h) (onUnits (under (formalOver A h))) q x).symm

theorem rho_line (h : A.support ⊆ (V : Set A.X.space))
    {M : Modules.Mod (A.X.restrict V).space.toRingedSpace} (l : Modules.Invertible M) :
    rho A (germ ((center_range A).le.trans h) (Descent.lineClass M l)) =
      Descent.lineClass ((Modules.inverse (under (formalOver A h))).obj M)
        (invertible (under (formalOver A h)) l) := by
  rw [rho_germ]
  exact picMap_apply _ _

end ANNS.ChapterIV.JetTopology.ComparisonLine.AlongCenter
