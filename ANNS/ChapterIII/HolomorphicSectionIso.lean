module

public import ANNS.ChapterIII.SectionVectorSheaf
public import ANNS.ChapterIII.BundleSheafIso

/-! # ANNS III.2.18. The complex-linear sheaf associated with a module isomorphism. -/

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

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H s) W)] (Q : Presentation A W s)

theorem push_section (a : P.sheaf ⟶ Q.sheaf) (u : P.HolSections U) :
    Q.IsSection U (fun y ↦ P.onFibers Q a y.val (u.val y)) := by
  have e : Q.predicate.ev (a.val.app (Opposite.op U) (P.ofSection u.property)) =
      (fun y ↦ P.onFibers Q a y.val (u.val y)) := by
    funext y
    rw [P.onFibers_apply Q,P.ev_ofSection]
  rw [← e]
  exact Q.ev_section _

def mapHol (a : P.sheaf ⟶ Q.sheaf) (U : Opens X) :
    P.HolSections U →ₗ[ℂ] Q.HolSections U where
  toFun u := ⟨_,P.push_section Q a u⟩
  map_add' _ _ := Subtype.ext (funext fun y ↦ map_add (P.onFibers Q a y.val) _ _)
  map_smul' _ _ := Subtype.ext (funext fun y ↦ map_smul (P.onFibers Q a y.val) _ _)

theorem mapHol_app (a : P.sheaf ⟶ Q.sheaf)
    (u : ANNS.ChapterII.Ringed.Descent.Frame.sec P.sheaf U) :
    P.mapHol Q a U (P.fromSheaf U u) = Q.fromSheaf U (a.val.app (Opposite.op U) u) :=
  Subtype.ext (funext fun y ↦ (P.onFibers_apply Q a u y).symm)

def mapSections (a : P.sheaf ⟶ Q.sheaf) : P.sectionSheaf ⟶ Q.sectionSheaf :=
  ⟨{ app := fun U ↦ ModuleCat.ofHom (P.mapHol Q a U.unop)
     naturality := by intro U V i; rfl }⟩

def sectionIso (a : P.sheaf ≅ Q.sheaf) : P.sectionSheaf ≅ Q.sectionSheaf where
  hom := P.mapSections Q a.hom
  inv := Q.mapSections P a.inv
  hom_inv_id := by
    ext U u
    exact Subtype.ext (funext fun y ↦ (P.fiberIso Q a y.val).symm_apply_apply (u.val y))
  inv_hom_id := by
    ext U u
    exact Subtype.ext (funext fun y ↦ (P.fiberIso Q a y.val).apply_symm_apply (u.val y))

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
