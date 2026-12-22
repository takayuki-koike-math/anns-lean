module

public import ANNS.ChapterIII.DolbeaultSheafGroups
public import ANNS.ChapterIII.DolbeaultDiscard

/-! # ANNS III.2.116. Compatibility with both the inclusion and forgetting supports -/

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

open ANNS.NonnegativeCohomology

variable [T2Space X] [SigmaCompactSpace X] (b : A.Pure n) (p : ℕ)

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (ComplexTangent.H s) W)] {Q : Presentation A W s}
variable {P p} (C : P.Encoding Q p)

variable (q : ℕ)

theorem ordinary_triangle (v : Dol P p q) :
    currentsToSheaf b C q (inclusion P p q v) = formsToSheaf b C q v := by
  obtain ⟨u,rfl⟩ := (ordinaryA P b p q).surjective v
  rw [← ordinary_commutes P b,currentsToSheaf,formsToSheaf,LinearEquiv.trans_apply,
    LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

theorem support_triangle (v : Dolc P b p q) :
    currentsToSheafC b C q (inclusionC P b p q v) = formsToSheafC b C q v := by
  obtain ⟨u,rfl⟩ := (supportA P b p q).surjective v
  rw [← support_commutes,currentsToSheafC,formsToSheafC,LinearEquiv.trans_apply,
    LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

theorem discard_forms (v : Dolc P b p q) :
    formsToSheaf b C q (discard P b p q v) =
      (LocalDeRham.Vector.forget (TopCat.of X) q).app Q.sectionSheaf (formsToSheafC b C q v) := by
  let := b.charted
  let := b.real ∞
  obtain ⟨u,rfl⟩ := (supportA P b p q).surjective v
  rw [← discard_resolution,formsToSheaf,formsToSheafC,LinearEquiv.trans_apply,
    LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  exact VectorResolution.change_apply (diagramA P b p) Q.sectionSheaf (sheafIso b C) q u

theorem discard_currents (v : DolKc P b p q) :
    currentsToSheaf b C q (discardK P b p q v) =
      (LocalDeRham.Vector.forget (TopCat.of X) q).app Q.sectionSheaf (currentsToSheafC b C q v) := by
  obtain ⟨u,rfl⟩ := (toCurrentsC P b p q).surjective v
  rw [inclusionC_eq,discard_square,ordinary_triangle,support_triangle,discard_forms]

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
