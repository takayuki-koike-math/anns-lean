module

public import ANNS.ChapterIII.DolbeaultCurrentSheaf
public import ANNS.ChapterII.LocalDRDiagram

/-! # ANNS III.2.114. The two sheaves as linear presheaves for II.3.65 -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}


open LocalDolbeault
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
set_option maxHeartbeats 2100000

namespace Dolbeault
variable (P)

def Aforms (p q : ℕ) : LinearOpenPresheaf.{0,0} X where
  obj U := ModuleCat.of ℂ (P.Form U p q)
  restriction _ _ i := P.restrictForm p q i
  restriction_refl _ _ := rfl
  restriction_comp _ _ _ _ _ _ := rfl

def Kforms (p q : ℕ) : LinearOpenPresheaf.{0,0} X where
  obj U := ModuleCat.of ℂ (P.CurrentForm U p q)
  restriction _ _ i := P.restrictCurrent p q i
  restriction_refl _ _ := rfl
  restriction_comp _ _ _ _ _ _ := rfl

theorem A_glues (p q : ℕ) : LocalDeRham.Glues (X := TopCat.of X) (Aforms P p q) := by
  apply (ANNS.ChapterII.definition_3_50_gluing _).mpr
  intro ι Q s h
  change ∀ i,P.Form (Q i) p q at s
  exact Form.glue Q s h

theorem K_glues (p q : ℕ) : LocalDeRham.Glues (X := TopCat.of X) (Kforms P p q) := by
  apply (ANNS.ChapterII.definition_3_50_gluing _).mpr
  intro ι Q s h
  change ∀ i,P.CurrentForm (Q i) p q at s
  exact Display.glue Q s h

def dA (p q : ℕ) : LinearOpenPresheaf.Hom (Aforms P p q) (Aforms P p (q+1)) where
  component U := P.dbar U p q
  natural _ _ _ _ := rfl

def dK (p q : ℕ) : LinearOpenPresheaf.Hom (Kforms P p q) (Kforms P p (q+1)) where
  component U := P.currentDbar U p q
  natural _ _ _ _ := rfl

def includeAK (p q : ℕ) : LinearOpenPresheaf.Hom (Aforms P p q) (Kforms P p q) where
  component U := P.embedForm U p q
  natural _ _ _ _ := rfl

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
