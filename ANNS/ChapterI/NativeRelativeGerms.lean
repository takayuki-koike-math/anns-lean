module

public import ANNS.ChapterI.NativeBinaryPresheaf
public import ANNS.ChapterI.RelativeCompactGerms

/-! # Extension of vanishing of an ordinary class past a compact set -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeOpenFlat
open BundleConnection.Primal

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))



local instance nativeGermSpaceAdd (W : Opens M) : ∀ p,AddCommGroup (Open.Space A W p) := fun _ ↦ inferInstance
local instance nativeGermSpaceModule (W : Opens M) : ∀ p,Module ℂ (Open.Space A W p) := fun _ ↦ inferInstance
local instance nativeGermCycleAdd (W : Opens M) (p : ℕ) :
    AddCommGroup (NonnegativeCohomology.cycles (d c hc A W) p) :=
  (NonnegativeCohomology.cycles (d c hc A W) p).addCommGroup
local instance nativeGermCycleModule (W : Opens M) (p : ℕ) :
    Module ℂ (NonnegativeCohomology.cycles (d c hc A W) p) :=
  (NonnegativeCohomology.cycles (d c hc A W) p).module
local instance nativeGermAdd (W : Opens M) (p : ℕ) : AddCommGroup (Cohomology c hc A W p) :=
  Submodule.Quotient.addCommGroup _
local instance nativeGermModule (W : Opens M) (p : ℕ) : Module ℂ (Cohomology c hc A W p) :=
  Submodule.Quotient.module _

variable [T2Space M] [SigmaCompactSpace M]

open NonnegativeCohomology NonnegativeMappingFiber LinearOpenComplex

theorem vanishes_near_compact (S : Set M) (hs : IsCompact S) (B W : Opens M) (hw : S ⊆ W)
    (hl : ∀ x ∈ S, ∀ V : Opens M, x ∈ V → ∃ U : Opens M, x ∈ U ∧ U ≤ V ∧ RestrictionIso c hc A B U)
    (p : ℕ) (x : Cohomology c hc A W p)
    (hx : cohomologyRestriction c hc A (W ⊓ B) W inf_le_left p x=0) :
    ∃ U : Opens M, ∃ h : U ≤ W, S ⊆ U ∧ cohomologyRestriction c hc A U W h p x=0 := by
  let := ChartedSpace.locallyCompactSpace E M
  let K := NativePrimalPresheaf.presheaf A
  let L := fun j ↦ (K j).intersect B
  let δ := NativePrimalPresheaf.presheafD A (c.nativePrimalConnection hc A)
  let ε := fun j ↦ (δ j).intersect B
  let f := fun j ↦ (K j).intoIntersection B
  revert hx
  refine Quotient.inductionOn x ?_
  intro α ha
  change cohomologyRestriction c hc A (W ⊓ B) W inf_le_left p (classOf _ (d_square c hc A W) p α)=0 at ha
  rw [cohomologyRestriction_classOf,classOf_zero_iff_previous] at ha
  obtain ⟨U,hU,hsU,H⟩ := relative_exact_near K L δ ε (fun j V ↦ d_square c hc A V j)
    (fun j V ↦ d_square c hc A (V ⊓ B) j) f
    (fun _ V β ↦ Open.restriction_d A (c.nativePrimalConnection hc A) (V ⊓ B) V inf_le_left β)
    (binary_primal c hc A) (fun j ↦ (binary_primal c hc A j).intersect B)
    S hs hl W hw p α.val α.property ha
  refine ⟨U,hU,hsU,?_⟩
  change cohomologyRestriction c hc A U W hU p (classOf _ (d_square c hc A W) p α)=0
  rw [cohomologyRestriction_classOf,classOf_zero_iff_previous]
  exact H

end ANNS.NativeOpenFlat
