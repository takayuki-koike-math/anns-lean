module

public import ANNS.ChapterI.NativeGeneralDuality
public import ANNS.ChapterI.AlgebraicPairingConsequences
public import ANNS.ChapterI.NonnegativeMappingFiber

/-! # I.8.49. Nondegeneracy and compactly supported primitives on arbitrary opens -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeFixedIntegration
open BundleConnection Primal

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

local instance ndPairModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance ndPairModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance ndPairModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance ndPairFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance

variable (U : Opens M)

local instance ndPairOpenGroup : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance ndPairOpenModule : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance ndPairOpenTopology : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance ndPairPrimalGroup : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance ndPairPrimalModule : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

variable (p q : ℕ) (h : p+q=n)

theorem openPoincarePairing_left_zero (x : NativeOpenFlat.Cohomology c hc A U p) :
    (∀ y, openPoincarePairing c hc A O K U p q h x y=0) ↔ x=0 :=
  AlgebraicPairing.left_zero (openPoincareEquiv c hc A O K U p q h) x

theorem openPoincarePairing_right_zero (y : NativeOpenCompact.Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U q) :
    (∀ x, openPoincarePairing c hc A O K U p q h x y=0) ↔ y=0 :=
  AlgebraicPairing.right_zero (openPoincareEquiv c hc A O K U p q h) y

open NonnegativeCohomology NonnegativeMappingFiber

theorem ordinary_primitive_iff_integrals_zero (α : cycles (NativeOpenFlat.d c hc A U) p) :
    (∃ β : Previous (fun j ↦ ↥(Primal.Open.Space A U j)) p, previousD (NativeOpenFlat.d c hc A U) p β=α.val) ↔
      ∀ η : cycles (NativeOpenCompact.d A (c.nativeConnection hc A) U) q,
        NativeRegularCurrent.openCurrentLM A (orderedBasis n p q h) volume O K U α.val η.val=0 := by
  rw [← classOf_zero_iff_previous _ (NativeOpenFlat.d_square c hc A U),
      ← openPoincarePairing_left_zero c hc A O K U p q h]
  exact ⟨fun H η ↦ H (classOf _ (NativeOpenCompact.d_square A (c.nativeConnection hc A)
    (c.nativeConnection_parallel hc A) U) q η), fun H y ↦ Quotient.inductionOn y H⟩

theorem compact_primitive_iff_integrals_zero
    (η : cycles (NativeOpenCompact.d A (c.nativeConnection hc A) U) q) :
    (∃ ξ : Previous (OpenTests A U) q,
      previousD (NativeOpenCompact.d A (c.nativeConnection hc A) U) q ξ=η.val) ↔
      ∀ α : cycles (NativeOpenFlat.d c hc A U) p,
        NativeRegularCurrent.openCurrentLM A (orderedBasis n p q h) volume O K U α.val η.val=0 := by
  rw [← classOf_zero_iff_previous _ (NativeOpenCompact.d_square A (c.nativeConnection hc A)
       (c.nativeConnection_parallel hc A) U), ← openPoincarePairing_right_zero c hc A O K U p q h]
  exact ⟨fun H α ↦ H (classOf _ (NativeOpenFlat.d_square c hc A U) p α),
    fun H x ↦ Quotient.inductionOn x H⟩

include O K h in
theorem openPoincare_finite_iff :
    FiniteDimensional ℂ (NativeOpenFlat.Cohomology c hc A U p) ↔
      FiniteDimensional ℂ (NativeOpenCompact.Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U q) :=
  AlgebraicPairing.finite_iff (openPoincareEquiv c hc A O K U p q h)

include O K h in
theorem openPoincare_finrank [FiniteDimensional ℂ (NativeOpenFlat.Cohomology c hc A U p)] :
    Module.finrank ℂ (NativeOpenFlat.Cohomology c hc A U p)=
      Module.finrank ℂ (NativeOpenCompact.Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U q) :=
  AlgebraicPairing.finrank_eq (openPoincareEquiv c hc A O K U p q h)

end ANNS.NativeFixedIntegration
