module

public import ANNS.ChapterI.NativeCompactPoincareSupport

/-! # Exactness detected by actual complementary-degree integrals

Both arguments use actual closed forms. In positive degrees the zero-class
criterion gives an actual primitive in the original flat complex.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeFixedIntegration
open BundleConnection

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [CompactSpace M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

local instance compactPoincareCriterionModelGroup (p : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin p)) := inferInstance
local instance compactPoincareCriterionModelComplex (p : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin p)) := inferInstance
local instance compactPoincareCriterionModelReal (p : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin p)) := inferInstance
local instance compactPoincareCriterionFiberGroup (p : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin p) x) := fun _ ↦ inferInstance
local instance compactPoincareCriterionTestGroup : ∀ p,AddCommGroup (OpenTests A ⊤ p) := fun _ ↦ inferInstance
local instance compactPoincareCriterionTestModule : ∀ p,Module ℂ (OpenTests A ⊤ p) := fun _ ↦ inferInstance


variable (p q : ℕ) (h : p+q=n)
    [FiniteDimensional ℂ (c.nativeDeRham hc A q)]
    [FiniteDimensional ℂ (c.nativeDeRham hc A (q+1))]

theorem compact_integrals_zero_iff (α : FlatPrimalDeRham.cycles c hc A p) :
    (∀ η : NonnegativeCohomology.cycles (NativeOpenCompact.d A (c.nativeConnection hc A) ⊤) q,
      NativeRegularCurrent.regularLM A (orderedBasis n p q h) MeasureTheory.volume O K α.val
        ((A.formCover (Fin q)).openTopEquiv K η.val)=0) ↔
      FlatPrimalDeRham.classOf c hc A p α=0 := by
  constructor
  · intro H
    apply (compactSupportPoincareEquivOfFinite c hc A O K p q h).injective
    rw [map_zero]
    apply LinearMap.ext
    intro y
    obtain ⟨η,rfl⟩ := (NonnegativeCohomology.boundaries
      (NativeOpenCompact.d A (c.nativeConnection hc A) ⊤)
      (NativeOpenCompact.d_square A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) ⊤) q).mkQ_surjective y
    exact (compactSupportPoincareEquivOfFinite_integral c hc A O K p q h α η).trans (H η)
  · intro H η
    rw [← compactSupportPoincareEquivOfFinite_integral c hc A O K p q h α η,H,map_zero]
    rfl

theorem compact_test_integrals_zero_iff
    (η : NonnegativeCohomology.cycles (NativeOpenCompact.d A (c.nativeConnection hc A) ⊤) q) :
    (∀ α : FlatPrimalDeRham.cycles c hc A p,
      NativeRegularCurrent.regularLM A (orderedBasis n p q h) MeasureTheory.volume O K α.val
        ((A.formCover (Fin q)).openTopEquiv K η.val)=0) ↔
      c.nativeCompactSupportClassOf hc A q η=0 := by
  constructor
  · intro H
    apply (Module.forall_dual_apply_eq_zero_iff ℂ (c.nativeCompactSupportClassOf hc A q η)).mp
    intro ℓ
    obtain ⟨x,hx⟩ := (compactSupportPoincareEquivOfFinite c hc A O K p q h).surjective ℓ
    obtain ⟨α,rfl⟩ := FlatPrimalDeRham.classOf_surjective c hc A p x
    rw [← hx,compactSupportPoincareEquivOfFinite_integral]
    exact H α
  · intro H α
    rw [← compactSupportPoincareEquivOfFinite_integral c hc A O K p q h α η,H,map_zero]

theorem compact_integrals_zero_iff_exists_primitive (hp : (p+1)+q=n)
    (α : FlatPrimalDeRham.cycles c hc A (p+1)) :
    (∀ η : NonnegativeCohomology.cycles (NativeOpenCompact.d A (c.nativeConnection hc A) ⊤) q,
      NativeRegularCurrent.regularLM A (orderedBasis n (p+1) q hp) MeasureTheory.volume O K α.val
        ((A.formCover (Fin q)).openTopEquiv K η.val)=0) ↔
      ∃ β,FlatPrimalDeRham.d c hc A p β=α.val := by
  rw [compact_integrals_zero_iff c hc A O K (p+1) q hp α]
  constructor
  · intro H
    have hmem : α ∈ FlatPrimalDeRham.boundaries c hc A (p+1) :=
      (Submodule.Quotient.mk_eq_zero _).mp H
    obtain ⟨β,hβ⟩ := hmem
    exact ⟨β,congrArg Subtype.val hβ⟩
  · rintro ⟨β,hβ⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨β,Subtype.ext hβ⟩

end ANNS.NativeFixedIntegration
