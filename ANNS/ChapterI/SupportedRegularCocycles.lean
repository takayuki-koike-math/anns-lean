module

public import ANNS.ChapterI.SupportedRegularDifferential
public import ANNS.ChapterI.CompactCurrentRepresentative

/-! # I.8.53. The signed compact current represented by a closed supported form -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Filter Topology Bundle MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeFixedIntegration
open BundleConnection

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

local instance instSupportedRegularCocyclesModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instSupportedRegularCocyclesModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instSupportedRegularCocyclesModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instSupportedRegularCocyclesFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance



local instance instSupportedRegularCocyclesOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance instSupportedRegularCocyclesOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance instSupportedRegularCocyclesOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance instSupportedRegularCocyclesPrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance instSupportedRegularCocyclesPrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

local notation "D" => c.dualAdaptedCenters hc A
local notation "δ" => CousinData.Cocycle.nativeDualD (c.dualLinearCocycle (r := r) hc)
  (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A)
local notation "∂₀" => NativeOpenCompact.d A (c.nativeConnection hc A) ⊤

local notation "d₀" => c.dualLinearCocycle (r := r) hc
local notation "hd₀" => c.dualLinearCocycle_flat (r := r) hc

variable (p q : ℕ) (h : p+q=n)

include K in
theorem supportedRegular_closed (η : NonnegativeCohomology.cycles ∂₀ q) :
    (d₀).KillsExactTests hd₀ D p (supportedRegular c hc A O p q h η.val) := by
  cases p with
  | zero => exact True.intro
  | succ k =>
    intro α
    have H := supportedRegular_d_apply c hc A O K k q (by omega) η.val α
    have hz : ∂₀ q η.val = 0 := η.property
    rw [hz] at H
    have he : supportedRegular c hc A O k (q+1) (by omega) 0 = 0 :=
      (supportedRegularLM c hc A O K k (q+1) (by omega)).map_zero
    rw [he,zero_apply] at H
    exact (mul_eq_zero.mp H.symm).resolve_left (CurrentSigns.sign_ne_zero n k)

/-- The class of the concrete compact current in integer degree q. -/
def supportedRegularClass (η : NonnegativeCohomology.cycles ∂₀ q) :
    DualSupportedCurrent c hc A q :=
  ((d₀).nativeCompactDegreeEquiv hd₀ D (q:ℤ)
    ((Module.finrank ℝ (Fin n → ℝ) : ℕ)-(p:ℤ)) (by simp; omega)).symm
      ((d₀).nativeCompactClass hd₀ D p (supportedRegular c hc A O p q h η.val)
        (supportedRegular_closed c hc A O K p q h η))

def testCycle (α : FlatPrimalDeRham.cycles c hc A p) :
    NonnegativeCohomology.cycles δ p := by
  refine ⟨(c.bidualFormsEquiv hc A p).symm α.val,?_⟩
  change δ p _ = 0
  apply (c.bidualFormsEquiv hc A (p+1)).injective
  rw [map_zero]
  refine (c.fromBidualForms_d hc A p _).trans ?_
  change FlatPrimalDeRham.d c hc A p
    (c.bidualFormsEquiv hc A p ((c.bidualFormsEquiv hc A p).symm α.val)) = 0
  rw [LinearEquiv.apply_symm_apply]
  exact α.property

omit [T2Space M] [SigmaCompactSpace M] in
theorem testCycle_class (α : FlatPrimalDeRham.cycles c hc A p) :
    c.primalFrechetCohomologyContinuousEquiv hc A p (c.primalFrechetClassOf hc A p α) =
      (d₀).nativeDualClassOf hd₀ D p (testCycle c hc A p α) := by
  cases p <;> rfl

end ANNS.NativeFixedIntegration
