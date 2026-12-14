module

public import ANNS.ChapterI.NativeIntegrationFiniteCover
public import ANNS.ChapterI.ExactFiniteDimensional
public import ANNS.ChapterI.FiniteCoverInduction
public import ANNS.ChapterI.NativeOpenCubeIntegration
public import ANNS.ChapterI.NativeIntegrationGlobalRepresentatives
public import ANNS.ChapterI.NativeCurrentMayerVietorisEndpoint
public import Mathlib.Algebra.FiveLemma
public import ANNS.ChapterI.NativeIntegrationNaturality
public import ANNS.ChapterI.NativeFlatQuotientNaturality
public import ANNS.ChapterI.NativeSignedQuotientNaturality
public import ANNS.ChapterI.NativeSignedHomologyRepresentatives
public import ANNS.ChapterI.NativeFlatMayerVietorisQuotients
public import ANNS.ChapterI.NativeSignedMayerVietorisQuotients

/-! # I.8.53: finite dimensionality on actual finite adapted cube covers

The true ordinary Mayer-Vietoris sequence proves finite dimensionality by
finite-cover induction. Actual integration transfers it to LF current
cohomology and proves equality of dimensions, including the global groups.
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

local instance integrationFiniteDimensionDiagramModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance integrationFiniteDimensionDiagramModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance integrationFiniteDimensionDiagramModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance integrationFiniteDimensionDiagramFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance


local instance integrationFiniteDimensionDiagramOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance integrationFiniteDimensionDiagramOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance integrationFiniteDimensionDiagramOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance integrationFiniteDimensionDiagramOpenSMul (U : Opens M) : ∀ p,ContinuousSMul ℂ (OpenTests A U p) :=
  fun p ↦ (A.formCover (Fin p)).openTest_continuousSMul U
local instance integrationFiniteDimensionDiagramOpenConstSMul (U : Opens M) : ∀ p,ContinuousConstSMul ℂ (OpenTests A U p) :=
  fun _ ↦ inferInstance
local instance integrationFiniteDimensionDiagramPrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance integrationFiniteDimensionDiagramPrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

local instance integrationFiniteDimensionDiagramCyclesAdd (U : Opens M) (q : ℕ) :
    AddCommGroup (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q) :=
  (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q).addCommGroup
local instance integrationFiniteDimensionDiagramCyclesModule (U : Opens M) (q : ℕ) :
    Module ℂ (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q) :=
  (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q).module


local instance integrationFiniteDimensionFlatGroup (W : Opens M) (p : ℕ) :
    AddCommGroup (NativeOpenFlat.Cohomology c hc A W p) := Submodule.Quotient.addCommGroup _
local instance integrationFiniteDimensionFlatModule (W : Opens M) (p : ℕ) :
    Module ℂ (NativeOpenFlat.Cohomology c hc A W p) := Submodule.Quotient.module _
local instance integrationFiniteDimensionCurrentGroup (W : Opens M) (p : ℕ) :
    AddCommGroup (NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) W p) := Submodule.Quotient.addCommGroup _
local instance integrationFiniteDimensionCurrentModule (W : Opens M) (p : ℕ) :
    Module ℂ (NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) W p) := Submodule.Quotient.module _




def FiniteOn (U : Opens M) : Prop :=
  ∀ p,FiniteDimensional ℂ (NativeOpenFlat.Cohomology c hc A U p)

omit [T2Space M] [SigmaCompactSpace M] in
theorem finiteOn_bot : FiniteOn c hc A ⊥ := by
  intro p
  let : Subsingleton (Primal.Open.Space A ⊥ p) := primal_bot_subsingleton c hc A p
  let : Subsingleton (NativeOpenFlat.Cohomology c hc A ⊥ p) := inferInstance
  infer_instance

omit [T2Space M] [SigmaCompactSpace M] in
theorem finiteOn_cube (U : Opens M) (hU : HasCubeChart c hc A U) : FiniteOn c hc A U := by
  obtain ⟨j,hj,ht⟩ := hU
  intro p
  cases p with
  | zero =>
    exact FiniteDimensional.of_injective
      (NativeOpenFlat.cubeOrdinaryZeroEquiv c hc A U j hj ht).toLinearMap
      (NativeOpenFlat.cubeOrdinaryZeroEquiv c hc A U j hj ht).injective
  | succ p =>
    let : Subsingleton (NativeOpenFlat.Cohomology c hc A U (p+1)) :=
      NativeOpenFlat.cubeOrdinary_positive c hc A U j hj ht p
    infer_instance

theorem finiteOn_union (U V : Opens M) (hU : FiniteOn c hc A U)
    (hV : FiniteOn c hc A V) (hW : FiniteOn c hc A (U ⊓ V)) : FiniteOn c hc A (U ⊔ V) := by
  intro p
  let := hU p
  let := hV p
  cases p with
  | zero =>
    exact FiniteDimensional.of_injective (NativeOpenFlat.diagonalOnQuotients c hc A U V 0)
      (NativeOpenFlat.diagonal_zero_injective c hc A U V)
  | succ p =>
    let := hW p
    exact ExactFiniteDimensional.of_exact (NativeOpenFlat.connectingOnQuotients c hc A U V p)
      (NativeOpenFlat.diagonalOnQuotients c hc A U V (p+1))
      (NativeOpenFlat.exact_quotients_at_union c hc A U V p)

theorem finiteOn_finset {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s → FiniteOn c hc A (t.inf U)) :
    FiniteOn c hc A (s.sup U) :=
  FiniteCoverInduction.finite_union (FiniteOn c hc A) (finiteOn_bot c hc A)
    (finiteOn_union c hc A) s U hgood

theorem finiteOn_finite_cube_cover {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s →
      t.inf U=⊥ ∨ HasCubeChart c hc A (t.inf U)) : FiniteOn c hc A (s.sup U) := by
  apply finiteOn_finset c hc A s U
  intro t ht hs
  rcases hgood t ht hs with he | he
  · rw [he]
    exact finiteOn_bot c hc A
  · exact finiteOn_cube c hc A (t.inf U) he

theorem current_finite_of_comparison (U : Opens M) (hfinite : FiniteOn c hc A U)
    (hcompare : ComparisonOn c hc A O K U) (p q : ℕ) (h : p+q=n) :
    FiniteDimensional ℂ (NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) U q) := by
  let := hfinite p
  exact FiniteDimensional.of_surjective (cohomologyMap c hc A O K U p q h) (hcompare p q h).2

include O K in
theorem current_finite_cube_cover {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s →
      t.inf U=⊥ ∨ HasCubeChart c hc A (t.inf U)) (p q : ℕ) (h : p+q=n) :
    FiniteDimensional ℂ (NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) (s.sup U) q) :=
  current_finite_of_comparison c hc A O K (s.sup U) (finiteOn_finite_cube_cover c hc A s U hgood)
    (comparisonOn_finite_cube_cover c hc A O K s U hgood) p q h

include O K in
theorem finite_cube_finrank_eq {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s →
      t.inf U=⊥ ∨ HasCubeChart c hc A (t.inf U)) (p q : ℕ) (h : p+q=n) :
    Module.finrank ℂ (NativeOpenFlat.Cohomology c hc A (s.sup U) p)=
      Module.finrank ℂ (NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) (s.sup U) q) :=
  (finiteCubeIntegrationEquiv c hc A O K s U hgood p q h).finrank_eq

theorem global_finite_cube_cover {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s →
      t.inf U=⊥ ∨ HasCubeChart c hc A (t.inf U)) (hcover : s.sup U=⊤) (p : ℕ) :
    FiniteDimensional ℂ (FlatPrimalDeRham.Cohomology c hc A p) := by
  have hfinite := finiteOn_finite_cube_cover c hc A s U hgood
  rw [hcover] at hfinite
  let := hfinite p
  exact FiniteDimensional.of_surjective (NativeOpenFlat.topCohomologyEquiv c hc A p).toLinearMap
    (NativeOpenFlat.topCohomologyEquiv c hc A p).surjective

include O in
theorem global_current_finite_cube_cover {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s →
      t.inf U=⊥ ∨ HasCubeChart c hc A (t.inf U)) (hcover : s.sup U=⊤)
    (p q : ℕ) (h : p+q=n) :
    FiniteDimensional ℂ (FlatBundleCurrents.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) K q) := by
  let := global_finite_cube_cover c hc A s U hgood hcover p
  exact FiniteDimensional.of_surjective (globalCohomologyMap c hc A O K p q h)
    (globalCohomologyMap_finite_cube_cover c hc A O K s U hgood hcover p q h).2

include O in
theorem global_finite_cube_finrank_eq {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s →
      t.inf U=⊥ ∨ HasCubeChart c hc A (t.inf U)) (hcover : s.sup U=⊤)
    (p q : ℕ) (h : p+q=n) :
    Module.finrank ℂ (FlatPrimalDeRham.Cohomology c hc A p)=
      Module.finrank ℂ (FlatBundleCurrents.Cohomology A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) K q) :=
  (globalFiniteCubeIntegrationEquiv c hc A O K s U hgood hcover p q h).finrank_eq

end ANNS.NativeFixedIntegration
