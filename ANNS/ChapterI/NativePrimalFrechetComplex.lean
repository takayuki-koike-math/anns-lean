module

public import ANNS.ChapterI.NativePrimalFrechetSpace

/-! # The actual primal connection and its C-infinity cohomology quotient

The differential is the existing primal connection. Its continuity is proved
using the canonical bidual coordinate identity. The quotient topology is
taken from the actual C-infinity form topology, including degree zero.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
open Set Bundle Filter Topology
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle
open BundleConnection

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {p : ℕ}

local instance primalFrechetComplexModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin k)) := inferInstance
local instance primalFrechetComplexModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin k)) := inferInstance
local instance primalFrechetComplexModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin k)) := inferInstance
local instance primalFrechetComplexFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := E) ((c.dualLinearCocycle (r := r) hc).NativeFiber
      (F := Fin r → ℂ) (c.dualLinearCocycle_flat hc)) (Fin k) x) := fun _ ↦ inferInstance

local instance primalFrechetComplexGroup : ∀ p,AddCommGroup (c.primalFrechetForms hc A p) := fun _ ↦ inferInstance
local instance primalFrechetComplexModule : ∀ p,Module ℂ (c.primalFrechetForms hc A p) := fun _ ↦ inferInstance
local instance primalFrechetComplexTopology : ∀ p,TopologicalSpace (c.primalFrechetForms hc A p) := fun _ ↦ inferInstance
local instance primalFrechetComplexNativeGroup : ∀ p,AddCommGroup (Forms (c.dualAdaptedCenters hc A) p) := fun _ ↦ inferInstance
local instance primalFrechetComplexNativeModule : ∀ p,Module ℂ (Forms (c.dualAdaptedCenters hc A) p) := fun _ ↦ inferInstance
local instance primalFrechetComplexNativeTopology : ∀ p,TopologicalSpace (Forms (c.dualAdaptedCenters hc A) p) := fun _ ↦ inferInstance

def primalFrechetD (p : ℕ) : c.primalFrechetForms hc A p →ₗ[ℂ] c.primalFrechetForms hc A (p+1) :=
  FlatPrimalDeRham.d c hc A p

theorem primalFrechetD_square (p : ℕ) (α : c.primalFrechetForms hc A p) :
    c.primalFrechetD hc A (p+1) (c.primalFrechetD hc A p α)=0 :=
  FlatPrimalDeRham.d_square c hc A p α

theorem primalFrechetNativeEquiv_d (p : ℕ) (α : c.primalFrechetForms hc A p) :
    c.primalFrechetNativeEquiv hc A (p+1) (c.primalFrechetD hc A p α)=
      (c.dualLinearCocycle (r := r) hc).nativeDualD (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A) p
        (c.primalFrechetNativeEquiv hc A p α) := by
  apply (c.bidualFormsEquiv hc A (p+1)).injective
  change (c.bidualFormsEquiv hc A (p+1))
    ((c.bidualFormsEquiv hc A (p+1)).symm (c.primalFrechetD hc A p α))=_
  rw [LinearEquiv.apply_symm_apply]
  have H := c.fromBidualForms_d hc A p (c.toBidualForms hc A α)
  rw [c.fromBidualForms_toBidualForms] at H
  exact H.symm

def primalFrechetDCLM (p : ℕ) : c.primalFrechetForms hc A p →L[ℂ] c.primalFrechetForms hc A (p+1) where
  toLinearMap := c.primalFrechetD hc A p
  cont := by
    apply continuous_induced_rng.mpr
    have H := (smoothDCLM (p := p) (c.dualAdaptedCenters hc A)
      ((c.dualLinearCocycle (r := r) hc).nativeConnection (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A))).continuous.comp
        (c.primalFrechetNativeEquiv hc A p).continuous
    exact H.congr (fun α ↦ (c.primalFrechetNativeEquiv_d hc A p α).symm)

abbrev primalFrechetDeRham (p : ℕ) :=
  NonnegativeCohomology.Cohomology (c.primalFrechetD hc A) (c.primalFrechetD_square hc A) p

instance primalFrechetDeRhamTopologicalAddGroup (p : ℕ) :
    IsTopologicalAddGroup (c.primalFrechetDeRham hc A p) := inferInstance
instance primalFrechetDeRhamContinuousSMul (p : ℕ) :
    ContinuousSMul ℂ (c.primalFrechetDeRham hc A p) := inferInstance

def primalFrechetCohomologyContinuousEquiv (p : ℕ) :
    c.primalFrechetDeRham hc A p ≃L[ℂ]
      (c.dualLinearCocycle (r := r) hc).nativeDeRham
        (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A) p :=
  (NonnegativeCohomology.cohomologyContinuousEquiv
    (c.primalFrechetD hc A) (c.primalFrechetD_square hc A)
    ((c.dualLinearCocycle (r := r) hc).nativeDualD (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A))
    ((c.dualLinearCocycle (r := r) hc).nativeDualD_square (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A))
    (c.primalFrechetNativeEquiv hc A) (c.primalFrechetNativeEquiv_d hc A) p).trans
      ((c.dualLinearCocycle (r := r) hc).nativeDualCohomologyContinuousEquiv
        (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A) p)

def primalFrechetAlgebraicEquiv (p : ℕ) :
    c.primalFrechetDeRham hc A p ≃ₗ[ℂ] FlatPrimalDeRham.Cohomology c hc A p := by
  cases p <;> exact LinearEquiv.refl ℂ _

def primalFrechetClassOf (p : ℕ) (α : FlatPrimalDeRham.cycles c hc A p) : c.primalFrechetDeRham hc A p :=
  NonnegativeCohomology.classOf (c.primalFrechetD hc A) (c.primalFrechetD_square hc A) p ⟨α.val,α.property⟩

theorem primalFrechetAlgebraicEquiv_classOf (p : ℕ) (α : FlatPrimalDeRham.cycles c hc A p) :
    c.primalFrechetAlgebraicEquiv hc A p (c.primalFrechetClassOf hc A p α)=FlatPrimalDeRham.classOf c hc A p α := by
  cases p <;> rfl

end ANNS.CousinData.Cocycle
