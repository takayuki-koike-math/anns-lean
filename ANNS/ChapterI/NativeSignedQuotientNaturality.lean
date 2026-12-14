module

public import ANNS.ChapterI.NativeSignedMayerVietorisQuotients
public import ANNS.ChapterI.NativeOpenCurrentRestriction
public import ANNS.ChapterI.NativeSignedPairCohomology
public import ANNS.ChapterI.CompactMayerVietorisQuotients

/-! # I.8.53: signed current quotient maps are actual LF restrictions

The actual signed chain maps preserve the current representatives. The
transported Mayer-Vietoris restriction and difference are thereby identified
with the existing restrictions on LF-current cohomology, including degree zero.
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

local instance signedQuotientNaturalityModelGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance signedQuotientNaturalityModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance signedQuotientNaturalityModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance signedQuotientNaturalityFiberGroup (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance


local instance signedQuotientNaturalityAdd (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance signedQuotientNaturalityModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance signedQuotientNaturalityTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance signedQuotientNaturalitySMul (U : Opens M) : ∀ p,ContinuousSMul ℂ (OpenTests A U p) :=
  fun p ↦ (A.formCover (Fin p)).openTest_continuousSMul U
local instance signedQuotientNaturalityConstSMul (U : Opens M) : ∀ p,ContinuousConstSMul ℂ (OpenTests A U p) := fun _ ↦ inferInstance

variable (U V : Opens M)

local instance signedQuotientNaturalityCyclesAdd (W : Opens M) (p : ℕ) :
    AddCommGroup (ContinuousDualComplex.cycles (openTestD A Γ W) p) :=
  (ContinuousDualComplex.cycles (openTestD A Γ W) p).addCommGroup
local instance signedQuotientNaturalityCyclesModule (W : Opens M) (p : ℕ) :
    Module ℂ (ContinuousDualComplex.cycles (openTestD A Γ W) p) :=
  (ContinuousDualComplex.cycles (openTestD A Γ W) p).module



local instance signedQuotientNaturalityHomologyGroup (W : Opens M) (p : ℕ) :
    AddCommGroup (NativeOpenCurrents.Cohomology A Γ hΓ W p) := Submodule.Quotient.addCommGroup _
local instance signedQuotientNaturalityHomologyModule (W : Opens M) (p : ℕ) :
    Module ℂ (NativeOpenCurrents.Cohomology A Γ hΓ W p) := Submodule.Quotient.module _
local instance signedQuotientNaturalityPairGroup (p : ℕ) :
    AddCommGroup (NativeOpenCurrents.Cohomology A Γ hΓ U p × NativeOpenCurrents.Cohomology A Γ hΓ V p) :=
  inferInstance
local instance signedQuotientNaturalityPairMonoid (p : ℕ) :
    AddCommMonoid (NativeOpenCurrents.Cohomology A Γ hΓ U p × NativeOpenCurrents.Cohomology A Γ hΓ V p) :=
  (signedQuotientNaturalityPairGroup A Γ hΓ U V p).toAddCommMonoid
local instance signedQuotientNaturalityPairModule (p : ℕ) :
    Module ℂ (NativeOpenCurrents.Cohomology A Γ hΓ U p × NativeOpenCurrents.Cohomology A Γ hΓ V p) :=
  inferInstance


def singleRestrictionMap (W Z : Opens M) (h : W ≤ Z) :
    complex A Γ hΓ n Z ⟶ complex A Γ hΓ n W :=
  ChainComplex.ofHom (fun p ↦ ModuleCat.ofHom (restriction A W Z h p).toLinearMap) (fun p ↦ by
    simp only [complex,ChainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact restriction_d A Γ n W Z h p)

def restrictionCycle (W Z : Opens M) (h : W ≤ Z) (p : ℕ) (a : cycles A Γ n Z p) :
    cycles A Γ n W p := by
  refine ⟨restriction A W Z h p a.val,?_⟩
  cases p with
  | zero => trivial
  | succ p =>
    change d A Γ n W p (restriction A W Z h (p+1) a.val)=0
    have ha : d A Γ n Z p a.val=0 := a.property
    rw [restriction_d,ha,map_zero]


theorem restrictionCycle_val (W Z : Opens M) (h : W ≤ Z) (p : ℕ) (a : cycles A Γ n Z p) :
    (restrictionCycle A Γ n W Z h p a).val=restriction A W Z h p a.val := rfl


theorem singleRestrictionMap_homologyClass (W Z : Opens M) (h : W ≤ Z) (p : ℕ)
    (a : cycles A Γ n Z p) :
    (HomologicalComplex.homologyMap (singleRestrictionMap A Γ hΓ n W Z h) p).hom
      (homologyClass A Γ hΓ n Z p a)=
        homologyClass A Γ hΓ n W p (restrictionCycle A Γ n W Z h p a) := by
  exact ModuleHomologyRepresentatives.homologyMap_cyclesMk (complex A Γ hΓ n Z)
    p ((ComplexShape.down ℕ).next p) rfl (complex A Γ hΓ n W)
    (singleRestrictionMap A Γ hΓ n W Z h) a.val (cycle_next_zero A Γ hΓ n Z p a)
    (restrictionCycle A Γ n W Z h p a).val
    (cycle_next_zero A Γ hΓ n W p (restrictionCycle A Γ n W Z h p a)) rfl

theorem homologyEquiv_restriction (W Z : Opens M) (h : W ≤ Z) (p : ℕ)
    (x : (complex A Γ hΓ n Z).homology p) :
    unsignedHomologyEquiv A Γ hΓ n W p
      ((HomologicalComplex.homologyMap (singleRestrictionMap A Γ hΓ n W Z h) p).hom x)=
        NativeOpenCurrents.cohomologyRestriction A Γ hΓ W Z h p
          (unsignedHomologyEquiv A Γ hΓ n Z p x) := by
  obtain ⟨a,rfl⟩ := homologyClass_surjective A Γ hΓ n Z p x
  rw [singleRestrictionMap_homologyClass,unsignedHomologyEquiv_homologyClass,
    unsignedHomologyEquiv_homologyClass,NativeOpenCurrents.cohomologyRestriction_classOf]
  congr 1


theorem restriction_pairFst : restrictionMap A Γ hΓ n U V ≫ pairFst A Γ hΓ n U V=
    singleRestrictionMap A Γ hΓ n U (U ⊔ V) le_sup_left := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ModuleCat.hom_ext
  rfl


theorem restriction_pairSnd : restrictionMap A Γ hΓ n U V ≫ pairSnd A Γ hΓ n U V=
    singleRestrictionMap A Γ hΓ n V (U ⊔ V) le_sup_right := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ModuleCat.hom_ext
  rfl


theorem difference_add_snd : differenceMap A Γ hΓ n U V+
    pairSnd A Γ hΓ n U V ≫ singleRestrictionMap A Γ hΓ n (U ⊓ V) V inf_le_right=
      pairFst A Γ hΓ n U V ≫ singleRestrictionMap A Γ hΓ n (U ⊓ V) U inf_le_left := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (restriction A (U ⊓ V) U inf_le_left p a.1-
    restriction A (U ⊓ V) V inf_le_right p a.2)+
      restriction A (U ⊓ V) V inf_le_right p a.2=_
  exact sub_add_cancel _ _

theorem pairCohomologyEquiv_restriction (p : ℕ) (x : (complex A Γ hΓ n (U ⊔ V)).homology p) :
    pairCohomologyEquiv A Γ hΓ n U V p ((restrictionHomology A Γ hΓ n U V p).hom x)=
      (NativeOpenCurrents.cohomologyRestriction A Γ hΓ U (U ⊔ V) le_sup_left p (unsignedHomologyEquiv A Γ hΓ n (U ⊔ V) p x),
       NativeOpenCurrents.cohomologyRestriction A Γ hΓ V (U ⊔ V) le_sup_right p (unsignedHomologyEquiv A Γ hΓ n (U ⊔ V) p x)) := by
  apply Prod.ext
  · change unsignedHomologyEquiv A Γ hΓ n U p
      ((HomologicalComplex.homologyMap (pairFst A Γ hΓ n U V) p).hom
        ((HomologicalComplex.homologyMap (restrictionMap A Γ hΓ n U V) p).hom x))=_
    change unsignedHomologyEquiv A Γ hΓ n U p
      ((HomologicalComplex.homologyMap (restrictionMap A Γ hΓ n U V) p ≫
        HomologicalComplex.homologyMap (pairFst A Γ hΓ n U V) p).hom x)=_
    rw [← HomologicalComplex.homologyMap_comp,restriction_pairFst,homologyEquiv_restriction]
  · change unsignedHomologyEquiv A Γ hΓ n V p
      ((HomologicalComplex.homologyMap (pairSnd A Γ hΓ n U V) p).hom
        ((HomologicalComplex.homologyMap (restrictionMap A Γ hΓ n U V) p).hom x))=_
    change unsignedHomologyEquiv A Γ hΓ n V p
      ((HomologicalComplex.homologyMap (restrictionMap A Γ hΓ n U V) p ≫
        HomologicalComplex.homologyMap (pairSnd A Γ hΓ n U V) p).hom x)=_
    rw [← HomologicalComplex.homologyMap_comp,restriction_pairSnd,homologyEquiv_restriction]

theorem homologyEquiv_difference (p : ℕ) (x : (pairComplex A Γ hΓ n U V).homology p) :
    unsignedHomologyEquiv A Γ hΓ n (U ⊓ V) p ((differenceHomology A Γ hΓ n U V p).hom x)=
      NativeOpenCurrents.cohomologyRestriction A Γ hΓ (U ⊓ V) U inf_le_left p (pairCohomologyEquiv A Γ hΓ n U V p x).1-
        NativeOpenCurrents.cohomologyRestriction A Γ hΓ (U ⊓ V) V inf_le_right p (pairCohomologyEquiv A Γ hΓ n U V p x).2 := by
  have he := congrArg (fun f : pairComplex A Γ hΓ n U V ⟶ complex A Γ hΓ n (U ⊓ V) ↦
      (HomologicalComplex.homologyMap f p).hom x)
    (difference_add_snd A Γ hΓ n U V)
  rw [HomologicalComplex.homologyMap_add,HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp] at he
  have he' := congrArg (unsignedHomologyEquiv A Γ hΓ n (U ⊓ V) p) he
  change unsignedHomologyEquiv A Γ hΓ n (U ⊓ V) p
    ((differenceHomology A Γ hΓ n U V p).hom x+
      (HomologicalComplex.homologyMap (singleRestrictionMap A Γ hΓ n (U ⊓ V) V inf_le_right) p).hom
        ((HomologicalComplex.homologyMap (pairSnd A Γ hΓ n U V) p).hom x))=
    unsignedHomologyEquiv A Γ hΓ n (U ⊓ V) p
      ((HomologicalComplex.homologyMap (singleRestrictionMap A Γ hΓ n (U ⊓ V) U inf_le_left) p).hom
        ((HomologicalComplex.homologyMap (pairFst A Γ hΓ n U V) p).hom x)) at he'
  rw [map_add,homologyEquiv_restriction,homologyEquiv_restriction] at he'
  exact eq_sub_iff_add_eq.mpr he'

theorem restrictionOnQuotients_apply (p : ℕ) (x : NativeOpenCurrents.Cohomology A Γ hΓ (U ⊔ V) p) :
    restrictionOnQuotients A Γ hΓ n U V p x=
      (NativeOpenCurrents.cohomologyRestriction A Γ hΓ U (U ⊔ V) le_sup_left p x,
       NativeOpenCurrents.cohomologyRestriction A Γ hΓ V (U ⊔ V) le_sup_right p x) := by
  change pairCohomologyEquiv A Γ hΓ n U V p
    ((restrictionHomology A Γ hΓ n U V p).hom ((unsignedHomologyEquiv A Γ hΓ n (U ⊔ V) p).symm x))=_
  rw [pairCohomologyEquiv_restriction,LinearEquiv.apply_symm_apply]

theorem differenceOnQuotients_apply (p : ℕ) (x : NativeOpenCurrents.Cohomology A Γ hΓ U p × NativeOpenCurrents.Cohomology A Γ hΓ V p) :
    differenceOnQuotients A Γ hΓ n U V p x=
      NativeOpenCurrents.cohomologyRestriction A Γ hΓ (U ⊓ V) U inf_le_left p x.1-
        NativeOpenCurrents.cohomologyRestriction A Γ hΓ (U ⊓ V) V inf_le_right p x.2 := by
  change unsignedHomologyEquiv A Γ hΓ n (U ⊓ V) p
    ((differenceHomology A Γ hΓ n U V p).hom ((pairCohomologyEquiv A Γ hΓ n U V p).symm x))=_
  rw [homologyEquiv_difference,LinearEquiv.apply_symm_apply]

end ANNS.NativeOpenSignedCurrents
