module

public import ANNS.ChapterI.NativeIntegrationCohomology
public import ANNS.ChapterI.NativeOpenCubeOrdinary
public import ANNS.ChapterI.NativeOpenCubeCurrents
public import ANNS.ChapterI.NativeOpenChartIntegral
public import ANNS.ChapterI.ExteriorPairingZero

/-! # Actual integration is an isomorphism on native local flat cubes

This is the local input for the general manifold comparison, inside an
ambient possibly nontrivial flat bundle. The zero-degree representative is
proved to be the actual intrinsic integral; positive degrees use the
proved primitive calculations on both actual complexes.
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

local instance cubeIntegrationInst1 (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance cubeIntegrationInst2 (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance cubeIntegrationInst3 (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance cubeIntegrationInst4 (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance

variable (U : Opens M)

local instance cubeIntegrationOpenGroup : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance cubeIntegrationOpenModule : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance cubeIntegrationOpenTopology : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance cubeIntegrationPrimalGroup : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance cubeIntegrationPrimalModule : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

local instance cubeIntegrationInst5 (q : ℕ) : AddCommGroup (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q) :=
  (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q).addCommGroup
local instance cubeIntegrationInst6 (q : ℕ) : Module ℂ (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q) :=
  (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q).module

variable (j : A.Index) (hU : (U : Set M) ⊆ (A.chart j).source)
    (ht : Primal.Open.domain A U j=CompactCube.standardDomain n)

omit c hc A O K U j hU ht in
theorem orderedBasis_zero_right (n : ℕ) :
    (orderedBasis n 0 n (by omega) : Fin 0 ⊕ Fin n → (Fin n → ℝ)) ∘ Sum.inr=Pi.basisFun ℝ (Fin n) := by
  funext i
  simp [orderedBasis]

theorem cubeIntegration_zero_current
    (η : NonnegativeCohomology.cycles (NativeOpenFlat.d c hc A U) 0) :
    integration c hc A O K U 0 n (by omega) η.val=
      OpenChart.cubeIntegralCurrent A U j hU ht
        (NativeOpenFlat.cubeOrdinaryZeroEquiv c hc A U j hU ht
          (NonnegativeCohomology.classOf _ (NativeOpenFlat.d_square c hc A U) 0 η)) := by
  let v := NativeOpenFlat.cubeOrdinaryZeroEquiv c hc A U j hU ht
    (NonnegativeCohomology.classOf _ (NativeOpenFlat.d_square c hc A U) 0 η)
  apply ContinuousLinearMap.ext
  intro f
  change NativeRegularCurrent.openCurrent A (orderedBasis n 0 n (by omega)) volume O K U η.val f=_
  rw [NativeRegularCurrent.openCurrent_chart A _ volume O K U j hU,
    OpenEuclideanForms.regularCurrent_apply,
    NativeOpenFlat.cube_closed_zero_constant c hc A U j hU ht η]
  let θ := OpenChart.cubeTests A U j hU ht n f
  let ev := (NormedSpace.inclusionInDoubleDual ℂ (Fin r → ℂ) v).restrictScalars ℝ
  have hsup : tsupport (fun y : Fin n → ℝ ↦ θ y (Pi.basisFun ℝ (Fin n))) ⊆ tsupport θ :=
    tsupport_comp_subset (g := fun (a : ((Fin n → ℝ) [⋀^Fin n]→L[ℝ] ((Fin r → ℂ) →L[ℂ] ℂ))) ↦
      a (Pi.basisFun ℝ (Fin n))) rfl θ
  have hi : Integrable (fun y : Fin n → ℝ ↦ θ y (Pi.basisFun ℝ (Fin n))) :=
    ((continuous_eval_const (fun i : Fin n ↦ Pi.basisFun ℝ (Fin n) i)).comp θ.contDiff.continuous).integrable_of_hasCompactSupport
      (θ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hsup)
  change (∫ y,ExteriorPairing.wedgeAlgebraic
    (OpenEuclideanForms.constantForm (Primal.Open.domain A U j) v y)
    (OpenChart.toTest A U j hU f y) (orderedBasis n 0 n (by omega)))=
      ev (CompactCube.standardIntegralCLM ((Fin r → ℂ) →L[ℂ] ℂ) n θ)
  rw [CompactCube.standardIntegralCLM_eq_integral,← ev.integral_comp_comm hi]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  change ExteriorPairing.wedgeAlgebraic
    (OpenEuclideanForms.constantForm (Primal.Open.domain A U j) v y)
    (OpenChart.toTest A U j hU f y) (orderedBasis n 0 n (by omega))=
      θ y (Pi.basisFun ℝ (Fin n)) v
  have hθ : θ y=OpenChart.toTest A U j hU f y := OpenChart.cubeTests_apply A U j hU ht n f y
  rw [hθ]
  by_cases hy : y ∈ Primal.Open.domain A U j
  · rw [OpenEuclideanForms.constantForm,OpenEuclideanForms.pack_apply_mem _ _ _ hy,
      ExteriorPairing.wedge_zero_const_apply,orderedBasis_zero_right]
  · rw [(OpenChart.toTest A U j hU f).zero_on_compl hy,
      ← ExteriorPairing.coefficient_eq_wedge]
    change (ExteriorPairing.coefficient _ _).toLinearMap 0=0
    exact map_zero _

def cubeZeroIntegrationEquiv : NativeOpenFlat.Cohomology c hc A U 0 ≃ₗ[ℂ]
    NativeOpenCurrents.Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U n :=
  (NativeOpenFlat.cubeOrdinaryZeroEquiv c hc A U j hU ht).trans
    (OpenChart.cubeTopEquiv A U j hU (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) ht).symm

omit [SigmaCompactSpace M] in
theorem cubeZeroIntegrationEquiv_classOf
    (η : NonnegativeCohomology.cycles (NativeOpenFlat.d c hc A U) 0) :
    cubeZeroIntegrationEquiv c hc A U j hU ht
      (NonnegativeCohomology.classOf _ (NativeOpenFlat.d_square c hc A U) 0 η)=
        OpenChart.cubeIntegralClass A U j hU (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) ht
          (NativeOpenFlat.cubeOrdinaryZeroEquiv c hc A U j hU ht
            (NonnegativeCohomology.classOf _ (NativeOpenFlat.d_square c hc A U) 0 η)) := by
  apply (OpenChart.cubeTopEquiv A U j hU (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) ht).injective
  rw [OpenChart.cubeTopEquiv_integral]
  exact (OpenChart.cubeTopEquiv A U j hU (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) ht).apply_symm_apply _

theorem cubeCohomologyMap_zero : cohomologyMap c hc A O K U 0 n (by omega)=
    (cubeZeroIntegrationEquiv c hc A U j hU ht).toLinearMap := by
  apply LinearMap.ext
  intro z
  refine Quotient.inductionOn z ?_
  intro η
  change cohomologyMap c hc A O K U 0 n (by omega)
    (NonnegativeCohomology.classOf _ (NativeOpenFlat.d_square c hc A U) 0 η)=
      cubeZeroIntegrationEquiv c hc A U j hU ht
        (NonnegativeCohomology.classOf _ (NativeOpenFlat.d_square c hc A U) 0 η)
  rw [cohomologyMap_classOf,cubeZeroIntegrationEquiv_classOf]
  apply congrArg (ContinuousDualComplex.classOf (openTestD A (c.nativeConnection hc A) U)
    (openTestD_comp A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U) n)
  apply Subtype.ext
  exact cubeIntegration_zero_current c hc A O K U j hU ht η

include hU ht in
theorem cubeCohomologyMap_bijective (p q : ℕ) (h : p+q=n) :
    Function.Bijective (cohomologyMap c hc A O K U p q h) := by
  cases p with
  | zero =>
    have hq : q=n := by omega
    subst q
    rw [cubeCohomologyMap_zero c hc A O K U j hU ht]
    exact (cubeZeroIntegrationEquiv c hc A U j hU ht).bijective
  | succ p =>
    let : Subsingleton (NativeOpenFlat.Cohomology c hc A U (p+1)) :=
      NativeOpenFlat.cubeOrdinary_positive c hc A U j hU ht p
    let : Subsingleton (NativeOpenCurrents.Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U q) :=
      OpenChart.cube_off_top A U j hU (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) ht q (by omega)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _,fun _ ↦ ⟨0,Subsingleton.elim _ _⟩⟩

def cubeIntegrationEquiv (p q : ℕ) (h : p+q=n) : NativeOpenFlat.Cohomology c hc A U p ≃ₗ[ℂ]
    NativeOpenCurrents.Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U q :=
  LinearEquiv.ofBijective (cohomologyMap c hc A O K U p q h)
    (cubeCohomologyMap_bijective c hc A O K U j hU ht p q h)

theorem cubeIntegrationEquiv_apply (p q : ℕ) (h : p+q=n) (α : NativeOpenFlat.Cohomology c hc A U p) :
    cubeIntegrationEquiv c hc A O K U j hU ht p q h α=cohomologyMap c hc A O K U p q h α := rfl

end ANNS.NativeFixedIntegration
