module

public import ANNS.ChapterI.NativeFiniteCoverDimension
public import ANNS.ChapterI.NativeOpenFlatRestriction
public import ANNS.ChapterI.NativeOpenCurrentRestriction
public import ANNS.ChapterI.NativeOpenCurrentGlobal
public import ANNS.ChapterI.NativeOpenFlatCohomology

/-! # I.8.53: smooth finiteCoverRepresentatives and exactness detected by currents

For a finite adapted cube cover, every closed actual LF current differs
from integration against an actual smooth closed form by an actual current
boundary. A smooth closed form is a current boundary exactly when it is
already a smooth boundary. These statements expose the content of the
proved intrinsic isomorphism at the finiteCoverRepresentative level.
-/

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

local instance (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance



local instance finiteCoverRepresentativeOpenGroup : ∀ p,AddCommGroup (OpenTests A (⊤ : Opens M) p) := fun _ ↦ inferInstance
local instance finiteCoverRepresentativeOpenModule : ∀ p,Module ℂ (OpenTests A (⊤ : Opens M) p) := fun _ ↦ inferInstance
local instance finiteCoverRepresentativeOpenTopology : ∀ p,TopologicalSpace (OpenTests A (⊤ : Opens M) p) := fun _ ↦ inferInstance
local instance finiteCoverRepresentativePrimalGroup : ∀ p,AddCommGroup (Primal.Open.Space A (⊤ : Opens M) p) := fun _ ↦ inferInstance
local instance finiteCoverRepresentativePrimalModule : ∀ p,Module ℂ (Primal.Open.Space A (⊤ : Opens M) p) := fun _ ↦ inferInstance
local instance finiteCoverRepresentativeGlobalGroup : ∀ p,AddCommGroup (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance
local instance finiteCoverRepresentativeGlobalModule : ∀ p,Module ℂ (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance
local instance finiteCoverRepresentativeGlobalTopology : ∀ p,TopologicalSpace (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance
local instance finiteCoverRepresentativeGlobalSMul : ∀ p,ContinuousSMul ℂ (FlatBundleCurrents.Tests A K p) :=
  fun p ↦ (A.formCover (Fin p)).testSpace_continuousSMul_complex K
local instance finiteCoverRepresentativeGlobalConstSMul : ∀ p,ContinuousConstSMul ℂ (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance



local instance : ∀ p,AddCommGroup (Primal.Forms A p) := fun _ ↦ inferInstance
local instance : ∀ p,Module ℂ (Primal.Forms A p) := fun _ ↦ inferInstance


variable {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s →
      t.inf U=⊥ ∨ HasCubeChart c hc A (t.inf U)) (hcover : s.sup U=⊤)

include hgood hcover in
theorem global_smooth_representative (p q : ℕ) (h : p+q=n)
    (T : FlatBundleCurrents.cycles A (c.nativeConnection hc A) K q) :
    ∃ a : FlatPrimalDeRham.cycles c hc A p,
      ∃ S : FlatBundleCurrents.Current A K (q+1),
        T.val-NativeRegularCurrent.regularLM A (orderedBasis n p q h) volume O K a.val=
          FlatBundleCurrents.differential A (c.nativeConnection hc A) K q S := by
  obtain ⟨z,hz⟩ := (globalCohomologyMap_finite_cube_cover c hc A O K s U hgood hcover p q h).2
    (FlatBundleCurrents.classOf A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K q T)
  obtain ⟨a,rfl⟩ := FlatPrimalDeRham.classOf_surjective c hc A p z
  rw [globalCohomologyMap_classOf] at hz
  obtain ⟨S,hS'⟩ := (ContinuousDualComplex.classOf_eq_iff
    (FlatBundleCurrents.testDifferential A (c.nativeConnection hc A) K)
    (FlatBundleCurrents.testDifferential_square A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) K) q T (globalIntegrationCycles c hc A O K p q h a)).mp hz.symm
  have hS := congrArg Subtype.val hS'
  refine ⟨a,S,?_⟩
  change FlatBundleCurrents.differential A (c.nativeConnection hc A) K q S=
    T.val-(globalIntegrationCycles c hc A O K p q h a).val at hS
  rw [globalIntegrationCycles_val] at hS
  exact hS.symm

omit O K s U hgood hcover [T2Space M] [SigmaCompactSpace M] in
theorem primalClassOf_zero_iff (p : ℕ) (a : FlatPrimalDeRham.cycles c hc A (p+1)) :
    FlatPrimalDeRham.classOf c hc A (p+1) a=0 ↔
      ∃ b : Primal.Forms A p,FlatPrimalDeRham.d c hc A p b=a.val := by
  change (Submodule.Quotient.mk a : FlatPrimalDeRham.Cohomology c hc A (p+1))=0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,congrArg Subtype.val hb⟩
  · rintro ⟨b,hb⟩
    exact ⟨b,Subtype.ext hb⟩

include hgood hcover in
theorem global_smooth_exact_iff_current_exact (p q : ℕ) (h : (p+1)+q=n)
    (a : FlatPrimalDeRham.cycles c hc A (p+1)) :
    (∃ S : FlatBundleCurrents.Current A K (q+1),
      FlatBundleCurrents.differential A (c.nativeConnection hc A) K q S=
        NativeRegularCurrent.regularLM A (orderedBasis n (p+1) q h) volume O K a.val) ↔
      ∃ b : Primal.Forms A p,FlatPrimalDeRham.d c hc A p b=a.val := by
  rw [← globalIntegrationCycles_val c hc A O K (p+1) q h a,
    ← FlatBundleCurrents.classOf_zero_iff A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) K q,
    ← globalCohomologyMap_classOf,← primalClassOf_zero_iff]
  constructor
  · intro he
    apply (globalCohomologyMap_finite_cube_cover c hc A O K s U hgood hcover (p+1) q h).1
    simpa only [map_zero] using he
  · intro he
    rw [he,map_zero]

end ANNS.NativeFixedIntegration
