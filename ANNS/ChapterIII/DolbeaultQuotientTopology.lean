module

public import ANNS.ChapterIII.DolbeaultTopologicalIdentity

/-! # ANNS III.2.115. Canonical quotient topologies on the algebraic groups of Definition III.2.115 -/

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

@[instance_reducible]
def topo : TopologicalSpace (Dol P p q) :=
  TopologicalSpace.induced (C.algebraic p q).symm inferInstance

def realization :
    letI := C.topo p q
    C.topDol p q ≃L[ℂ] Dol P p q := by
  letI := C.topo p q
  exact ⟨C.algebraic p q,continuous_induced_rng.mpr (by
    exact continuous_id.congr fun x ↦ ((C.algebraic p q).symm_apply_apply x).symm),continuous_induced_dom⟩

theorem cover_class (D : Cover P) (v : C.topDol p q) :
    D.algebraic p q (C.compareCovers p q D v) = C.algebraic p q v := by
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rfl

theorem topo_eq (D : Cover P) : C.topo p q = D.topo p q := by
  have e : (D.algebraic p q).symm =
      ((C.algebraic p q).symm.trans (C.compareCovers p q D).toLinearEquiv) := by
    ext v
    apply (D.algebraic p q).injective
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.trans_apply]
    exact ((C.cover_class p q D _).trans ((C.algebraic p q).apply_symm_apply v)).symm
  unfold topo
  rw [e]
  change _ = TopologicalSpace.induced ((C.compareCovers p q D) ∘ (C.algebraic p q).symm) _
  rw [← induced_compose]
  exact congrArg (TopologicalSpace.induced (C.algebraic p q).symm)
    (C.compareCovers p q D).toHomeomorph.isInducing.eq_induced

variable [T2Space X] [SigmaCompactSpace X] (K : CompactExhaustion X) (b : A.Pure n)

@[instance_reducible]
def topoC : TopologicalSpace (Dolc P b p q) :=
  TopologicalSpace.induced (C.algebraicC p q K b).symm inferInstance

def realizationC :
    letI := C.topoC p q K b
    C.topDolC p q K ≃L[ℂ] Dolc P b p q := by
  letI := C.topoC p q K b
  exact ⟨C.algebraicC p q K b,continuous_induced_rng.mpr (by
    exact continuous_id.congr fun x ↦ ((C.algebraicC p q K b).symm_apply_apply x).symm),continuous_induced_dom⟩

theorem lf_class (D : Cover P) (L : CompactExhaustion X) (v : C.topDolC p q K) :
    D.algebraicC p q L b (C.compareLF p q K D L v) = C.algebraicC p q K b v := by
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rfl

theorem topoC_eq (D : Cover P) (L : CompactExhaustion X) :
    C.topoC p q K b = D.topoC p q L b := by
  have e : (D.algebraicC p q L b).symm =
      ((C.algebraicC p q K b).symm.trans (C.compareLF p q K D L).toLinearEquiv) := by
    ext v
    apply (D.algebraicC p q L b).injective
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.trans_apply]
    exact ((C.lf_class p q K b D L _).trans ((C.algebraicC p q K b).apply_symm_apply v)).symm
  unfold topoC
  rw [e]
  change _ = TopologicalSpace.induced ((C.compareLF p q K D L) ∘ (C.algebraicC p q K b).symm) _
  rw [← induced_compose]
  exact congrArg (TopologicalSpace.induced (C.algebraicC p q K b).symm)
    (C.compareLF p q K D L).toHomeomorph.isInducing.eq_induced

end Cover

end FormTopology

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
