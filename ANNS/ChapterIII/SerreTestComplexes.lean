module

public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import ANNS.ChapterIII.SerreHausdorffNext
public import ANNS.ChapterIII.SerrePrimal
public import ANNS.ChapterIII.DolbeaultTopologicalIdentity

/-! # ANNS III.2.132. Ordinary and compact test complexes, with Fréchet and strict LF topologies -/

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

namespace FormTopology.Cover
open Dolbeault DolbeaultQuotient
variable (C : Cover P) (p q : ℕ)

/-- Compactly supported currents as the strong dual of the Fréchet test complex. -/
abbrev dualGlobal := DualGroup (C.differential p) (C.differential_sq p) q

def evaluateGlobal : C.dualGlobal p q →ₗ[ℂ] StrongDual ℂ (C.topDol p q) :=
  duality (C.differential p) (C.differential_sq p) q

theorem evaluateGlobal_surjective : Surjective (C.evaluateGlobal p q) :=
  duality_surjective _ _ _

theorem evaluateGlobal_bijective :
    Bijective (C.evaluateGlobal p q) ↔ T2Space (C.topDol p (q+1)) :=
  duality_bijective_iff _ _ _

variable [T2Space X] (L : CompactExhaustion X)

instance lf_polynormable : PolynormableSpace ℂ (C.LF p q L) := by
  let : LocallyConvexSpace ℂ (C.LF p q L) := by
    apply (locallyConvexSpace_iff_exists_convex_subset_zero ℂ _).mpr
    intro U hU
    obtain ⟨S,hS,hc,hs⟩ :=
      (locallyConvexSpace_iff_exists_convex_subset_zero ℝ _).mp inferInstance U hU
    exact ⟨S,hS,convex_of_nonneg_surjective_algebraMap ℂ
      (fun {z} hz ↦ ⟨z.re,(Complex.nonneg_iff.mp hz).1,
        Complex.ext rfl (Complex.nonneg_iff.mp hz).2⟩) hc,hs⟩
  infer_instance

/-- Ordinary currents as the strong dual of the strict LF test complex. -/
abbrev dualLF := DualGroup (C.dCompact p L) (C.sqCompact p L) q

def evaluateLF : C.dualLF p q L →ₗ[ℂ] StrongDual ℂ (C.topDolC p q L) :=
  duality (C.dCompact p L) (C.sqCompact p L) q

theorem evaluateLF_surjective : Surjective (C.evaluateLF p q L) :=
  duality_surjective _ _ _

theorem supported_criterion :
    ExactPrimal (C.dCompact p L) (C.sqCompact p L) q ↔ T2Space (C.topDolC p q L) :=
  primal_iff _ _ _

theorem transpose_criterion :
    Bijective (C.evaluateLF p q L) ↔ ExactTranspose (C.dCompact p L) q :=
  and_iff_left (C.evaluateLF_surjective p q L) |>.trans (duality_injective_iff _ _ _)

end FormTopology.Cover

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
