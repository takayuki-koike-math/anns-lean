module

public import ANNSUedaBridge.StableRestriction

/-! # ANNS IV.6.13. The TVS isomorphism in IV.2.30(i) at every stable order. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open Line.InfinitesimalLayer
namespace Logarithmic
set_option Elab.async false
set_option maxHeartbeats 420000
variable {J : Type} {Ω : Set X} {U V : Opens C} {m n : ℕ}


open Oka.Grauert Oka.Stein Oka.Grauert.Serre
open ANNS.ChapterIV.GermCohomology Logarithmic
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext

open scoped Line.GlobalJet

open AnalyticPicard AnalyticGerm FormalCoefficient



variable [TopologicalSpace (convergent C).HOne] [IsTopologicalAddGroup (convergent C).HOne]
  [ContinuousSMul ℂ (convergent C).HOne] [T2Space (convergent C).HOne]
  [TopologicalSpace (jets C n).HOne] [IsTopologicalAddGroup (jets C n).HOne]
  [ContinuousSMul ℂ (jets C n).HOne] [T2Space (jets C n).HOne]

open scoped QuotientGroup

section Comparison

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℂ F] [T2Space F]
    (hf : FiniteDimensional ℂ E) (P : Submodule ℂ E) (f : E →ₗ[ℂ] F)
    (e : P = f.ker)

def finiteQuotient (hf : FiniteDimensional ℂ E) (P : Submodule ℂ E) (f : E →ₗ[ℂ] F)
    (e : P = f.ker) : (E ⧸ P) ≃L[ℂ] f.range := by
  haveI : T2Space (E ⧸ P) := by
    apply IsTopologicalAddGroup.t2Space_iff_zero_closed.mpr
    rw [← P.isQuotientMap_mkQ.isClosed_preimage]
    have e0 : P.mkQ ⁻¹' {0} = (P : Set E) := by
      ext x
      exact Submodule.Quotient.mk_eq_zero _
    rw [e0]
    exact P.isClosed_of_finiteDimensional
  exact ((Submodule.quotEquivOfEq _ _ e).trans f.quotKerEquivRange).toContinuousLinearEquiv

theorem finiteQuotient_apply (x : E) :
    (finiteQuotient hf P f e (Submodule.Quotient.mk x)).val = f x := by
  change (f.quotKerEquivRange (Submodule.quotEquivOfEq _ _ e (Submodule.Quotient.mk x))).val = _
  rw [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivRange_apply_mk]

end Comparison


/-- IV.2.30(i) with the quotient topology on the source and the subspace topology
on the range. The underlying map is induced by restriction. -/
def stableQuotient (hs : FiniteDimensional ℂ (convergent C).HOne)
    (e : formalSubspace C = (linearRestriction C n).ker) :
    ((convergent C).HOne ⧸ formalSubspace C) ≃L[ℂ] (linearRestriction C n).range :=
  finiteQuotient hs _ _ e

theorem stableQuotient_apply (hs : FiniteDimensional ℂ (convergent C).HOne)
    (e : formalSubspace C = (linearRestriction C n).ker) (x : (convergent C).HOne) :
    (stableQuotient hs e (Submodule.Quotient.mk x)).val = restriction C n x :=
  finiteQuotient_apply hs _ _ e x

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
