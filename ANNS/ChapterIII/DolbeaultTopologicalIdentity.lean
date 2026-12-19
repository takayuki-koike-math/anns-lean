module

public import ANNS.ChapterIII.DolbeaultTopologicalGroups
public import ANNS.ChapterIII.DolbeaultTopologicalTransport
public import ANNS.ChapterIII.DolbeaultIsomorphism

/-! # ANNS III.2.115. The topological groups compute III.2.115 and carry the same maps -/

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


open ANNS.SmoothFunctions
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

namespace FormTopology
open Positivity Set.powersetCard Topology

namespace Cover
variable (C : Cover P) (p q : ℕ)

open ANNS.NonnegativeCohomology DolbeaultQuotient

open Dolbeault

def algebraic : C.topDol p q ≃ₗ[ℂ] Dol P p q :=
  DolbeaultQuotient.transport _ (square (C.differential p) (C.differential_sq p))
    (P.dbar ⊤ p) (fun _ s ↦ P.dbar_square s) (C.readForm p) (fun _ _ ↦ rfl) q

def compareCovers (D : Cover P) : C.topDol p q ≃L[ℂ] D.topDol p q :=
  transportCL _ (C.differential_sq p) _ (D.differential_sq p)
    (fun j ↦ C.changeCover p j D) (fun _ _ ↦ rfl) q

variable [T2Space X] (K : CompactExhaustion X)

def compareLF (D : Cover P) (L : CompactExhaustion X) :
    C.topDolC p q K ≃L[ℂ] D.topDolC p q L :=
  transportCL _ (C.sqCompact p K) _ (D.sqCompact p L)
    (fun j ↦ C.changeLF p j K D L) (fun _ _ ↦ rfl) q

variable [SigmaCompactSpace X] (b : A.Pure n)

def compactForm : C.LF p q K ≃ₗ[ℂ] compactA P b p q where
  toFun v := ⟨C.readForm p q v.val,(compactA_iff b _).mpr v.property⟩
  invFun v := ⟨(C.readForm p q).symm v.val,(compactA_iff b _).mp v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def algebraicC : C.topDolC p q K ≃ₗ[ℂ] Dolc P b p q :=
  DolbeaultQuotient.transport _ (square (C.dCompact p K) (C.sqCompact p K))
    (dc P b p) (dc_square P b p) (fun j ↦ C.compactForm p j K b) (fun _ _ ↦ rfl) q

theorem algebraic_forget (v : C.topDolC p q K) :
    C.algebraic p q (C.discardCL p q K v) =
      discard P b p q (C.algebraicC p q K b v) := by
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rfl

end Cover

end FormTopology

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
