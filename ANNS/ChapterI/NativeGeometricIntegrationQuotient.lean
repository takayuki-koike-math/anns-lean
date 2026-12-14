module

public import ANNS.ChapterI.NativeGeometricIntegrationTotal
public import ANNS.ChapterI.IntegerCurrentRepresentatives

/-! # The all-degree complex map is the existing intrinsic quotient map

The identification preserves the actual current representing each smooth
form. It therefore transfers bijectivity to the original ANNS integration
map, rather than merely producing an abstract cohomology isomorphism.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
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

local instance NativeGeometricIntegrationQuotientLocal1 (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance NativeGeometricIntegrationQuotientLocal2 (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance NativeGeometricIntegrationQuotientLocal3 (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance NativeGeometricIntegrationQuotientLocal4 (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance
local instance NativeGeometricIntegrationQuotientLocal5 (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance NativeGeometricIntegrationQuotientLocal6 (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance NativeGeometricIntegrationQuotientLocal7 (U : Opens M) : ∀ p,AddCommGroup (NativeGeometricCurrents.Space A
    (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U p) := fun _ ↦ inferInstance
local instance NativeGeometricIntegrationQuotientLocal8 (U : Opens M) : ∀ p,Module ℂ (NativeGeometricCurrents.Space A
    (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U p) := fun _ ↦ inferInstance
local instance NativeGeometricIntegrationQuotientLocal9 (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance NativeGeometricIntegrationQuotientLocal10 (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance NativeGeometricIntegrationQuotientLocal11 (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance NativeGeometricIntegrationQuotientLocal12 (U : Opens M) : ∀ p,ContinuousSMul ℂ (OpenTests A U p) :=
  fun p ↦ (A.formCover (Fin p)).openTest_continuousSMul U
local instance NativeGeometricIntegrationQuotientLocal13 (U : Opens M) : ∀ p,ContinuousConstSMul ℂ (OpenTests A U p) := fun _ ↦ inferInstance

def nonnegativeCurrentEquiv (U : Opens M) (p q : ℕ) (h : p+q=n) :
    NonnegativeCohomology.Cohomology
      (NativeGeometricCurrents.d A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U)
      (NativeGeometricCurrents.d_square A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U) p ≃ₗ[ℂ]
    NativeOpenCurrents.Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U q :=
  ContinuousDualComplex.nonnegativeUnsignedEquiv (openTestD A (c.nativeConnection hc A) U)
    (openTestD_comp A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U) n
    (fun j hj ↦ NativeOpenCurrents.openTests_subsingleton A U j (by simpa using hj)) q p (by omega)

theorem nonnegativeCurrentEquiv_map (U : Opens M) (p q : ℕ) (h : p+q=n)
    (x : NativeOpenFlat.Cohomology c hc A U p) :
    nonnegativeCurrentEquiv c hc A U p q h (integrationNonnegativeCohomology c hc A O K U p x)=
      cohomologyMap c hc A O K U p q h x := by
  refine Quotient.inductionOn x (fun α ↦ ?_)
  let β := NonnegativeCohomology.cyclesMap (NativeOpenFlat.d c hc A U)
    (NativeGeometricCurrents.d A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U)
    (geometricIntegration c hc A O K U) (geometricIntegration_d c hc A O K U) p α
  have hh := ContinuousDualComplex.nonnegativeUnsignedEquiv_classOf
    (openTestD A (c.nativeConnection hc A) U)
    (openTestD_comp A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U) n
    (fun j hj ↦ NativeOpenCurrents.openTests_subsingleton A U j (by simpa using hj)) q p (by omega) β
  refine hh.trans ?_
  change ContinuousDualComplex.classOf (openTestD A (c.nativeConnection hc A) U)
    (openTestD_comp A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U) q _=
    ContinuousDualComplex.classOf (openTestD A (c.nativeConnection hc A) U)
      (openTestD_comp A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U) q _
  congr 1
  apply Subtype.ext
  exact geometricIntegration_object c hc A O K U p q h α.val

theorem integrationNonnegative_bijective_iff (U : Opens M) (p q : ℕ) (h : p+q=n) :
    Bijective (integrationNonnegativeCohomology c hc A O K U p) ↔
      Bijective (cohomologyMap c hc A O K U p q h) := by
  let e := nonnegativeCurrentEquiv c hc A U p q h
  constructor
  · intro H
    constructor
    · intro x y hxy
      apply H.1
      apply e.injective
      exact (nonnegativeCurrentEquiv_map c hc A O K U p q h x).trans
        (hxy.trans (nonnegativeCurrentEquiv_map c hc A O K U p q h y).symm)
    · intro y
      obtain ⟨x,hx⟩ := H.2 (e.symm y)
      refine ⟨x,?_⟩
      rw [← nonnegativeCurrentEquiv_map,hx]
      exact e.apply_symm_apply y
  · intro H
    constructor
    · intro x y hxy
      apply H.1
      rw [← nonnegativeCurrentEquiv_map c hc A O K U p q h x,
        ← nonnegativeCurrentEquiv_map c hc A O K U p q h y,hxy]
    · intro y
      obtain ⟨x,hx⟩ := H.2 (e y)
      exact ⟨x,e.injective ((nonnegativeCurrentEquiv_map c hc A O K U p q h x).trans hx)⟩

end ANNS.NativeFixedIntegration
