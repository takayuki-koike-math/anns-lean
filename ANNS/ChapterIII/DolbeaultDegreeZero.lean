module

public import ANNS.ChapterIII.DolbeaultCompactSections

/-! # ANNS III.2.115. Degree zero for any holomorphic vector bundle -/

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

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (ComplexTangent.H s) W)] {Q : Presentation A W s}
variable {P} (C : P.Encoding Q p)

def degreeZero : Dol P p 0 ≃ₗ[ℂ] Q.HolSections ⊤ :=
  (zeroEquiv (P.dbar ⊤ p) (fun _ v ↦ P.dbar_square v)).trans (C.kernelEquiv ⊤).symm

variable [T2Space X] [SigmaCompactSpace X] (b : A.Pure n)

def closedC : sectionsC Q →ₗ[ℂ] cycles (dc P b p) 0 where
  toFun v := ⟨⟨C.toForm ⊤ v.val,(toForm_compact b C _).mpr v.property⟩,
    Subtype.ext (C.kernelEquiv ⊤ v.val).property⟩
  map_add' v w := Subtype.ext (Subtype.ext (map_add (C.toForm ⊤) v.val w.val))
  map_smul' c v := Subtype.ext (Subtype.ext (map_smul (C.toForm ⊤) c v.val))

theorem closedC_bijective : Function.Bijective (closedC C b) := by
  refine ⟨fun _ _ h ↦ Subtype.ext (C.toForm_injective ⊤
    (congrArg (fun v ↦ v.val.val) h)),?_⟩
  intro v
  obtain ⟨u,hu⟩ : v.val.val ∈ LinearMap.range (C.toForm ⊤) := by
    rw [C.image]
    exact congrArg Subtype.val (show dc P b p 0 v.val = 0 from v.property)
  refine ⟨⟨u,(toForm_compact b C u).mp ?_⟩,Subtype.ext (Subtype.ext hu)⟩
  exact hu.symm ▸ v.val.property

def degreeZeroC : Dolc P b p 0 ≃ₗ[ℂ] sectionsC Q :=
  (zeroEquiv (dc P b p) (dc_square P b p)).trans
    (LinearEquiv.ofBijective (closedC C b) (closedC_bijective C b)).symm

def omegaZero (b : A.Pure n) (p : ℕ) (E : Object A r) :
    Dol E.data p 0 ≃ₗ[ℂ] (Tangent.valued b p E).data.HolSections ⊤ :=
  degreeZero (Tangent.omegaEncoding b p E)

def omegaZeroC (p : ℕ) (E : Object A r) :
    Dolc E.data b p 0 ≃ₗ[ℂ] sectionsC (Tangent.valued b p E).data :=
  degreeZeroC (Tangent.omegaEncoding b p E) b

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
