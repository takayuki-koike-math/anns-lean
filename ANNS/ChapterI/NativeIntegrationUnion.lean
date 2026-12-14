module

public import ANNS.ChapterI.NativeIntegrationMayerVietorisDiagram
public import ANNS.ChapterI.NativeCurrentMayerVietorisEndpoint
public import Mathlib.Algebra.FiveLemma
public import ANNS.ChapterI.NativeIntegrationNaturality
public import ANNS.ChapterI.NativeFlatQuotientNaturality
public import ANNS.ChapterI.NativeSignedQuotientNaturality
public import ANNS.ChapterI.NativeSignedHomologyRepresentatives
public import ANNS.ChapterI.NativeFlatMayerVietorisQuotients
public import ANNS.ChapterI.NativeSignedMayerVietorisQuotients

/-! # I.8.53: intrinsic comparison is closed under binary open unions

The complete native Mayer-Vietoris diagram and mathlib's five lemma prove
bijectivity on U union V from U, V and their intersection. Degree zero uses
the proved top-current endpoint; no negative-degree term is silently assumed.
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

local instance integrationUnionDiagramModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance integrationUnionDiagramModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance integrationUnionDiagramModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance integrationUnionDiagramFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance


local instance integrationUnionDiagramOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance integrationUnionDiagramOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance integrationUnionDiagramOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance integrationUnionDiagramOpenSMul (U : Opens M) : ∀ p,ContinuousSMul ℂ (OpenTests A U p) :=
  fun p ↦ (A.formCover (Fin p)).openTest_continuousSMul U
local instance integrationUnionDiagramOpenConstSMul (U : Opens M) : ∀ p,ContinuousConstSMul ℂ (OpenTests A U p) :=
  fun _ ↦ inferInstance
local instance integrationUnionDiagramPrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance integrationUnionDiagramPrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

local instance integrationUnionDiagramCyclesAdd (U : Opens M) (q : ℕ) :
    AddCommGroup (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q) :=
  (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q).addCommGroup
local instance integrationUnionDiagramCyclesModule (U : Opens M) (q : ℕ) :
    Module ℂ (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q) :=
  (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q).module


local instance integrationUnionFlatGroup (W : Opens M) (p : ℕ) :
    AddCommGroup (NativeOpenFlat.Cohomology c hc A W p) := Submodule.Quotient.addCommGroup _
local instance integrationUnionFlatModule (W : Opens M) (p : ℕ) :
    Module ℂ (NativeOpenFlat.Cohomology c hc A W p) := Submodule.Quotient.module _
local instance integrationUnionCurrentGroup (W : Opens M) (p : ℕ) :
    AddCommGroup (NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) W p) := Submodule.Quotient.addCommGroup _
local instance integrationUnionCurrentModule (W : Opens M) (p : ℕ) :
    Module ℂ (NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) W p) := Submodule.Quotient.module _


def ComparisonOn (U : Opens M) : Prop :=
  ∀ p q (h : p+q=n),Function.Bijective (cohomologyMap c hc A O K U p q h)

variable (U V : Opens M)

theorem pairCohomologyMap_bijective (p q : ℕ) (h : p+q=n)
    (hU : Function.Bijective (cohomologyMap c hc A O K U p q h))
    (hV : Function.Bijective (cohomologyMap c hc A O K V p q h)) :
    Function.Bijective (pairCohomologyMap c hc A O K U V p q h) := by
  constructor
  · intro x y he
    exact Prod.ext (hU.1 (congrArg Prod.fst he)) (hV.1 (congrArg Prod.snd he))
  · rintro ⟨x,y⟩
    obtain ⟨a,ha⟩ := hU.2 x
    obtain ⟨b,hb⟩ := hV.2 y
    exact ⟨(a,b),Prod.ext ha hb⟩

theorem cohomologyMap_union_zero_bijective
    (hU : Function.Bijective (cohomologyMap c hc A O K U 0 n (by omega)))
    (hV : Function.Bijective (cohomologyMap c hc A O K V 0 n (by omega)))
    (hW : Function.Injective (cohomologyMap c hc A O K (U ⊓ V) 0 n (by omega))) :
    Function.Bijective (cohomologyMap c hc A O K (U ⊔ V) 0 n (by omega)) := by
  exact LinearMap.bijective_of_bijective_of_injective_of_left_exact
    (NativeOpenFlat.diagonalOnQuotients c hc A U V 0)
    (NativeOpenFlat.differenceOnQuotients c hc A U V 0)
    (NativeOpenSignedCurrents.restrictionOnQuotients A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n U V n)
    (NativeOpenSignedCurrents.differenceOnQuotients A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n U V n)
    (cohomologyMap c hc A O K (U ⊔ V) 0 n (by omega))
    (pairCohomologyMap c hc A O K U V 0 n (by omega))
    (cohomologyMap c hc A O K (U ⊓ V) 0 n (by omega))
    (cohomologyMap_diagonal c hc A O K U V 0 n (by omega)).symm
    (cohomologyMap_difference c hc A O K U V 0 n (by omega)).symm
    (LinearMap.exact_iff.mpr (NativeOpenFlat.exact_quotients_at_pair c hc A U V 0).symm)
    (LinearMap.exact_iff.mpr (NativeOpenSignedCurrents.exact_quotients_at_pair A
      (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U V n).symm)
    (pairCohomologyMap_bijective c hc A O K U V 0 n (by omega) hU hV) hW
    (NativeOpenFlat.diagonal_zero_injective c hc A U V)
    (NativeOpenSignedCurrents.restrictionOnQuotients_injective A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n U V n (by simp))

theorem comparisonOn_union (hU : ComparisonOn c hc A O K U)
    (hV : ComparisonOn c hc A O K V) (hW : ComparisonOn c hc A O K (U ⊓ V)) :
    ComparisonOn c hc A O K (U ⊔ V) := by
  intro p q hpq
  cases p with
  | zero =>
    have hq : q=n := by omega
    subst q
    exact cohomologyMap_union_zero_bijective c hc A O K U V
      (hU 0 n (by omega)) (hV 0 n (by omega)) (hW 0 n (by omega)).1
  | succ p =>
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (NativeOpenFlat.differenceOnQuotients c hc A U V p)
      (NativeOpenFlat.connectingOnQuotients c hc A U V p)
      (NativeOpenFlat.diagonalOnQuotients c hc A U V (p+1))
      (NativeOpenFlat.differenceOnQuotients c hc A U V (p+1))
      (NativeOpenSignedCurrents.differenceOnQuotients A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) n U V (q+1))
      (NativeOpenSignedCurrents.connectingOnQuotients A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) n U V q)
      (NativeOpenSignedCurrents.restrictionOnQuotients A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) n U V q)
      (NativeOpenSignedCurrents.differenceOnQuotients A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) n U V q)
      (pairCohomologyMap c hc A O K U V p (q+1) (by omega))
      (cohomologyMap c hc A O K (U ⊓ V) p (q+1) (by omega))
      (cohomologyMap c hc A O K (U ⊔ V) (p+1) q hpq)
      (pairCohomologyMap c hc A O K U V (p+1) q hpq)
      (cohomologyMap c hc A O K (U ⊓ V) (p+1) q hpq)
      (cohomologyMap_difference c hc A O K U V p (q+1) (by omega)).symm
      (cohomologyMap_connecting c hc A O K U V p q (by omega)).symm
      (cohomologyMap_diagonal c hc A O K U V (p+1) q hpq).symm
      (cohomologyMap_difference c hc A O K U V (p+1) q hpq).symm
      (LinearMap.exact_iff.mpr (NativeOpenFlat.exact_quotients_at_intersection c hc A U V p).symm)
      (LinearMap.exact_iff.mpr (NativeOpenFlat.exact_quotients_at_union c hc A U V p).symm)
      (LinearMap.exact_iff.mpr (NativeOpenFlat.exact_quotients_at_pair c hc A U V (p+1)).symm)
      (LinearMap.exact_iff.mpr (NativeOpenSignedCurrents.exact_quotients_at_intersection A
        (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U V q).symm)
      (LinearMap.exact_iff.mpr (NativeOpenSignedCurrents.exact_quotients_at_union A
        (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U V q).symm)
      (LinearMap.exact_iff.mpr (NativeOpenSignedCurrents.exact_quotients_at_pair A
        (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U V q).symm)
      (pairCohomologyMap_bijective c hc A O K U V p (q+1) (by omega)
        (hU p (q+1) (by omega)) (hV p (q+1) (by omega))).2
      (hW p (q+1) (by omega))
      (pairCohomologyMap_bijective c hc A O K U V (p+1) q hpq (hU (p+1) q hpq) (hV (p+1) q hpq))
      (hW (p+1) q hpq).1

end ANNS.NativeFixedIntegration
