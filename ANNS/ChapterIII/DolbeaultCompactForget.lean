module

public import ANNS.ChapterIII.DolbeaultTopologicalIdentity
public import ANNS.ChapterIII.DolbeaultTestSupport
public import ANNS.ChapterIII.DolbeaultDiscard

/-! # ANNS III.2.132. On compact manifolds the two quotient maps agree -/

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
    [TopologicalSpace (TotalSpace (H r) W)]
variable {P} {Q : Presentation A W r}
open scoped ComplexConjugate ComplexOrder Matrix
set_option maxRecDepth 6000
set_option maxHeartbeats 1850000
set_option backward.defeqAttrib.useBackward true

namespace Dolbeault
variable (P) [CompactSpace X] [T2Space X] [SigmaCompactSpace X] (b : A.Pure n)

def unwrap (p q : ℕ) : compactA P b p q ≃ₗ[ℂ] P.Form ⊤ p q where
  toFun := Subtype.val
  invFun v := ⟨v,(tests_iff b v).mpr ⟨Set.univ,isCompact_univ,fun _ _ he ↦ (he trivial).elim⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

def forgetIso (p q : ℕ) : Dolc P b p q ≃ₗ[ℂ] Dol P p q :=
  DolbeaultQuotient.transport _ (dc_square P b p)
    (P.dbar ⊤ p) (fun _ w ↦ P.dbar_square w) (unwrap P b p) (fun _ _ ↦ rfl) q

theorem forgetIso_apply (p q : ℕ) (v : Dolc P b p q) :
    forgetIso P b p q v = discard P b p q v := by
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rfl

end Dolbeault

namespace FormTopology.Cover
open Dolbeault
variable [CompactSpace X] [SigmaCompactSpace X] [T2Space X]
variable (b : A.Pure n) (C : Cover P) (p q : ℕ) (L : CompactExhaustion X)

include b in
theorem discard_bijective : Bijective (C.discardCL p q L) := by
  let e := ((C.algebraicC p q L b).trans (forgetIso P b p q)).trans (C.algebraic p q).symm
  suffices h : ⇑(C.discardCL p q L) = e by rw [h]; exact e.bijective
  funext v
  apply (C.algebraic p q).injective
  rw [algebraic_forget _ _ _ _ b, ← forgetIso_apply]
  exact ((C.algebraic p q).apply_symm_apply _).symm

end FormTopology.Cover

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
