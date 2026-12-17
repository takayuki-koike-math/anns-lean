module

public import ANNS.ChapterIII.HolomorphicSectionSpace

/-! # ANNS III.2.17. The vector-space valued sheaf underlying the holomorphic module in III.2.12. -/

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

def sectionPresheaf : TopCat.Presheaf (ModuleCat.{0} ℂ) (TopCat.of X) where
  obj U := ModuleCat.of ℂ (P.HolSections U.unop)
  map f := ModuleCat.ofHom (P.resHol f.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl

def underlyingGroups : P.predicate.groups ≅
    P.sectionPresheaf ⋙ forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0} :=
  NatIso.ofComponents (fun U ↦ AddEquiv.toAddCommGrpIso (P.fromSheaf U.unop))
    (fun _ ↦ rfl)

theorem section_isSheaf : P.sectionPresheaf.IsSheaf :=
  (TopCat.Presheaf.isSheaf_iff_isSheaf_comp'
    (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}) P.sectionPresheaf).mpr
    (TopCat.Presheaf.isSheaf_of_iso P.underlyingGroups P.predicate.isSheaf)

def sectionSheaf : TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of X) :=
  ⟨P.sectionPresheaf,P.section_isSheaf⟩

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
