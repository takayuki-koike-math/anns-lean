module

public import ANNS.ChapterIII.DolbeaultResolutionMaps

/-! # ANNS III.2.116. The isomorphisms from forms to currents are induced by inclusion -/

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

variable (q : ℕ)

theorem ordinary_commutes (v : (LocalDeRham.H (TopCat.of X) q).obj (coeff P b p)) :
    ordinaryK P b p q v = inclusion P p q (ordinaryA P b p q v) := by
  let := b.charted
  let := b.real ∞
  exact (comparison P b p).ordinary_induced (resolutionA P b p) (resolutionK P b p) rfl q v

theorem support_commutes (v : (LocalDeRham.Hc (TopCat.of X) q).obj (coeff P b p)) :
    supportK P b p q v = inclusionC P b p q (supportA P b p q v) := by
  let := b.charted
  let := b.real ∞
  exact (comparison P b p).compact_induced (resolutionA P b p) (resolutionK P b p) rfl q v

def toCurrents : Dol P p q ≃ₗ[ℂ] DolK P p q :=
  (ordinaryA P b p q).symm.trans (ordinaryK P b p q)

def toCurrentsC : Dolc P b p q ≃ₗ[ℂ] DolKc P b p q :=
  (supportA P b p q).symm.trans (supportK P b p q)

theorem inclusion_eq (v : Dol P p q) :
    toCurrents P b p q v = inclusion P p q v := by
  obtain ⟨u,rfl⟩ := (ordinaryA P b p q).surjective v
  rw [toCurrents,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,ordinary_commutes]

theorem inclusionC_eq (v : Dolc P b p q) :
    toCurrentsC P b p q v = inclusionC P b p q v := by
  obtain ⟨u,rfl⟩ := (supportA P b p q).surjective v
  rw [toCurrentsC,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,support_commutes]

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
