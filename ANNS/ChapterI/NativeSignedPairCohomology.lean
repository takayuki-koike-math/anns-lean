module

public import ANNS.ChapterI.NativeSignedHomologyRepresentatives

/-! # Actual product homology on native manifold opens

The equivalence comes from the actual projections and inclusions of the
native product complex. Their identities are proved before passing to
mathlib homology and to the existing concrete quotient spaces.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeOpenSignedCurrents
open BundleConnection

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    (Γ : Atlas A) (hΓ : ParallelFrames A Γ) (n : ℕ)

local instance signedPairModelGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance signedPairModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance signedPairModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance signedPairFiberGroup (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance


local instance signedPairAdd (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance signedPairModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance signedPairTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance signedPairSMul (U : Opens M) : ∀ p,ContinuousSMul ℂ (OpenTests A U p) :=
  fun p ↦ (A.formCover (Fin p)).openTest_continuousSMul U
local instance signedPairConstSMul (U : Opens M) : ∀ p,ContinuousConstSMul ℂ (OpenTests A U p) := fun _ ↦ inferInstance

variable (U V : Opens M)

def pairFst : pairComplex A Γ hΓ n U V ⟶ complex A Γ hΓ n U :=
  ChainComplex.ofHom (fun _ ↦ ModuleCat.ofHom (LinearMap.fst ℂ _ _)) (fun p ↦ by
    simp only [complex,pairComplex,ChainComplex.of_d]
    apply ModuleCat.hom_ext
    rfl)

def pairSnd : pairComplex A Γ hΓ n U V ⟶ complex A Γ hΓ n V :=
  ChainComplex.ofHom (fun _ ↦ ModuleCat.ofHom (LinearMap.snd ℂ _ _)) (fun p ↦ by
    simp only [complex,pairComplex,ChainComplex.of_d]
    apply ModuleCat.hom_ext
    rfl)

def pairInl : complex A Γ hΓ n U ⟶ pairComplex A Γ hΓ n U V :=
  ChainComplex.ofHom (fun _ ↦ ModuleCat.ofHom (LinearMap.inl ℂ _ _)) (fun p ↦ by
    simp only [complex,pairComplex,ChainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro η
    change (d A Γ n U p η,d A Γ n V p 0)=(d A Γ n U p η,0)
    rw [map_zero])

def pairInr : complex A Γ hΓ n V ⟶ pairComplex A Γ hΓ n U V :=
  ChainComplex.ofHom (fun _ ↦ ModuleCat.ofHom (LinearMap.inr ℂ _ _)) (fun p ↦ by
    simp only [complex,pairComplex,ChainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro η
    change (d A Γ n U p 0,d A Γ n V p η)=(0,d A Γ n V p η)
    rw [map_zero])

theorem pair_inl_fst : pairInl A Γ hΓ n U V ≫ pairFst A Γ hΓ n U V=𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ModuleCat.hom_ext
  rfl

theorem pair_inr_snd : pairInr A Γ hΓ n U V ≫ pairSnd A Γ hΓ n U V=𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ModuleCat.hom_ext
  rfl

theorem pair_inl_snd : pairInl A Γ hΓ n U V ≫ pairSnd A Γ hΓ n U V=0 := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ModuleCat.hom_ext
  rfl

theorem pair_inr_fst : pairInr A Γ hΓ n U V ≫ pairFst A Γ hΓ n U V=0 := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ModuleCat.hom_ext
  rfl

theorem pair_total : pairFst A Γ hΓ n U V ≫ pairInl A Γ hΓ n U V+
    pairSnd A Γ hΓ n U V ≫ pairInr A Γ hΓ n U V=𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro η
  change (η.1,0)+(0,η.2)=η
  exact Prod.ext (add_zero η.1) (zero_add η.2)

def pairHomologyEquiv (p : ℕ) : (pairComplex A Γ hΓ n U V).homology p ≃ₗ[ℂ]
    ((complex A Γ hΓ n U).homology p × (complex A Γ hΓ n V).homology p) := by
  let a := (HomologicalComplex.homologyMap (pairFst A Γ hΓ n U V) p).hom
  let b := (HomologicalComplex.homologyMap (pairSnd A Γ hΓ n U V) p).hom
  let i := (HomologicalComplex.homologyMap (pairInl A Γ hΓ n U V) p).hom
  let j := (HomologicalComplex.homologyMap (pairInr A Γ hΓ n U V) p).hom
  have ai : a.comp i=LinearMap.id := by
    change (HomologicalComplex.homologyMap (pairInl A Γ hΓ n U V) p ≫
      HomologicalComplex.homologyMap (pairFst A Γ hΓ n U V) p).hom=LinearMap.id
    rw [← HomologicalComplex.homologyMap_comp,pair_inl_fst,HomologicalComplex.homologyMap_id]
    rfl
  have bj : b.comp j=LinearMap.id := by
    change (HomologicalComplex.homologyMap (pairInr A Γ hΓ n U V) p ≫
      HomologicalComplex.homologyMap (pairSnd A Γ hΓ n U V) p).hom=LinearMap.id
    rw [← HomologicalComplex.homologyMap_comp,pair_inr_snd,HomologicalComplex.homologyMap_id]
    rfl
  have aj : a.comp j=0 := by
    change (HomologicalComplex.homologyMap (pairInr A Γ hΓ n U V) p ≫
      HomologicalComplex.homologyMap (pairFst A Γ hΓ n U V) p).hom=0
    rw [← HomologicalComplex.homologyMap_comp,pair_inr_fst,HomologicalComplex.homologyMap_zero]
    rfl
  have bi : b.comp i=0 := by
    change (HomologicalComplex.homologyMap (pairInl A Γ hΓ n U V) p ≫
      HomologicalComplex.homologyMap (pairSnd A Γ hΓ n U V) p).hom=0
    rw [← HomologicalComplex.homologyMap_comp,pair_inl_snd,HomologicalComplex.homologyMap_zero]
    rfl
  have total : i.comp a+j.comp b=LinearMap.id := by
    change (HomologicalComplex.homologyMap (pairFst A Γ hΓ n U V) p ≫
      HomologicalComplex.homologyMap (pairInl A Γ hΓ n U V) p+
      HomologicalComplex.homologyMap (pairSnd A Γ hΓ n U V) p ≫
      HomologicalComplex.homologyMap (pairInr A Γ hΓ n U V) p).hom=LinearMap.id
    rw [← HomologicalComplex.homologyMap_comp,← HomologicalComplex.homologyMap_comp,
      ← HomologicalComplex.homologyMap_add,pair_total,HomologicalComplex.homologyMap_id]
    rfl
  refine LinearEquiv.ofLinearMap (a.prod b) (i.coprod j) ?_ ?_
  · apply LinearMap.ext
    intro η
    change (a (i η.1+j η.2),b (i η.1+j η.2))=η
    simp only [map_add]
    change ((a.comp i) η.1+(a.comp j) η.2,(b.comp i) η.1+(b.comp j) η.2)=η
    rw [ai,aj,bi,bj]
    simp
  · exact total

def pairCohomologyEquiv (p : ℕ) : (pairComplex A Γ hΓ n U V).homology p ≃ₗ[ℂ]
    (NativeOpenCurrents.Cohomology A Γ hΓ U p × NativeOpenCurrents.Cohomology A Γ hΓ V p) :=
  (pairHomologyEquiv A Γ hΓ n U V p).trans
    ((unsignedHomologyEquiv A Γ hΓ n U p).prodCongr (unsignedHomologyEquiv A Γ hΓ n V p))

end ANNS.NativeOpenSignedCurrents
