module

public import ANNS.ChapterI.NativeFlatMayerVietorisQuotients
public import ANNS.ChapterI.NativeOpenFlatRestriction
public import ANNS.ChapterI.NativeSignedPairCohomology
public import ANNS.ChapterI.CompactMayerVietorisQuotients

/-! # I.8.53: native quotient Mayer-Vietoris maps are actual restrictions

The homology maps of actual native cochain maps preserve representatives.
Product projections then identify the transported diagonal and difference
with literal restriction and restriction-minus-restriction on the existing
cohomology quotients. No naturality condition is supplied as an input.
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

namespace ANNS.NativeOpenFlat
open BundleConnection.Primal

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

variable (U V : Opens M)

local instance flatQuotientNaturalitySpaceAdd (W : Opens M) : ∀ p,AddCommGroup (Open.Space A W p) := fun _ ↦ inferInstance
local instance flatQuotientNaturalitySpaceModule (W : Opens M) : ∀ p,Module ℂ (Open.Space A W p) := fun _ ↦ inferInstance
local instance flatQuotientNaturalityCycleAdd (W : Opens M) (p : ℕ) :
    AddCommGroup (NonnegativeCohomology.cycles (d c hc A W) p) :=
  (NonnegativeCohomology.cycles (d c hc A W) p).addCommGroup
local instance flatQuotientNaturalityCycleModule (W : Opens M) (p : ℕ) :
    Module ℂ (NonnegativeCohomology.cycles (d c hc A W) p) :=
  (NonnegativeCohomology.cycles (d c hc A W) p).module
local instance flatQuotientNaturalityAdd (W : Opens M) (p : ℕ) : AddCommGroup (Cohomology c hc A W p) :=
  Submodule.Quotient.addCommGroup _
local instance flatQuotientNaturalityModule (W : Opens M) (p : ℕ) : Module ℂ (Cohomology c hc A W p) :=
  Submodule.Quotient.module _


theorem restrictionMap_homologyClass (W Z : Opens M) (h : W ≤ Z) (p : ℕ)
    (a : cycles c hc A Z p) :
    (HomologicalComplex.homologyMap (restrictionMap c hc A W Z h) p).hom
      (homologyClass c hc A Z p a)=homologyClass c hc A W p
        (NonnegativeCohomology.cyclesMap (d c hc A Z) (d c hc A W)
          (fun _ ↦ Open.restriction A W Z h)
          (fun _ b ↦ Open.restriction_d A (c.nativePrimalConnection hc A) W Z h b) p a) := by
  apply ModuleHomologyRepresentatives.homologyMap_cyclesMk
    (complex c hc A Z) p (p+1) ((ComplexShape.up ℕ).next_eq' rfl)
    (complex c hc A W) (restrictionMap c hc A W Z h)
  rfl

theorem homologyEquiv_restriction (W Z : Opens M) (h : W ≤ Z) (p : ℕ)
    (x : (complex c hc A Z).homology p) :
    homologyEquiv c hc A W p
      ((HomologicalComplex.homologyMap (restrictionMap c hc A W Z h) p).hom x)=
        cohomologyRestriction c hc A W Z h p (homologyEquiv c hc A Z p x) := by
  obtain ⟨a,rfl⟩ := homologyClass_surjective c hc A Z p x
  rw [restrictionMap_homologyClass,homologyEquiv_homologyClass,
    homologyEquiv_homologyClass,cohomologyRestriction_classOf]

theorem diagonal_pairFst : diagonalMap c hc A U V ≫ pairFst c hc A U V=
    restrictionMap c hc A U (U ⊔ V) le_sup_left := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ModuleCat.hom_ext
  rfl

theorem diagonal_pairSnd : diagonalMap c hc A U V ≫ pairSnd c hc A U V=
    restrictionMap c hc A V (U ⊔ V) le_sup_right := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ModuleCat.hom_ext
  rfl

theorem difference_add_snd : differenceMap c hc A U V+
    pairSnd c hc A U V ≫ restrictionMap c hc A (U ⊓ V) V inf_le_right=
      pairFst c hc A U V ≫ restrictionMap c hc A (U ⊓ V) U inf_le_left := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (Open.restriction A (U ⊓ V) U inf_le_left a.1-
    Open.restriction A (U ⊓ V) V inf_le_right a.2)+
      Open.restriction A (U ⊓ V) V inf_le_right a.2=_
  exact sub_add_cancel _ _

theorem pairCohomologyEquiv_diagonal (p : ℕ) (x : (complex c hc A (U ⊔ V)).homology p) :
    pairCohomologyEquiv c hc A U V p ((diagonalCohomology c hc A U V p).hom x)=
      (cohomologyRestriction c hc A U (U ⊔ V) le_sup_left p (homologyEquiv c hc A (U ⊔ V) p x),
       cohomologyRestriction c hc A V (U ⊔ V) le_sup_right p (homologyEquiv c hc A (U ⊔ V) p x)) := by
  apply Prod.ext
  · change homologyEquiv c hc A U p
      ((HomologicalComplex.homologyMap (pairFst c hc A U V) p).hom
        ((HomologicalComplex.homologyMap (diagonalMap c hc A U V) p).hom x))=_
    change homologyEquiv c hc A U p
      ((HomologicalComplex.homologyMap (diagonalMap c hc A U V) p ≫
        HomologicalComplex.homologyMap (pairFst c hc A U V) p).hom x)=_
    rw [← HomologicalComplex.homologyMap_comp,diagonal_pairFst,homologyEquiv_restriction]
  · change homologyEquiv c hc A V p
      ((HomologicalComplex.homologyMap (pairSnd c hc A U V) p).hom
        ((HomologicalComplex.homologyMap (diagonalMap c hc A U V) p).hom x))=_
    change homologyEquiv c hc A V p
      ((HomologicalComplex.homologyMap (diagonalMap c hc A U V) p ≫
        HomologicalComplex.homologyMap (pairSnd c hc A U V) p).hom x)=_
    rw [← HomologicalComplex.homologyMap_comp,diagonal_pairSnd,homologyEquiv_restriction]

theorem homologyEquiv_difference (p : ℕ) (x : (pairComplex c hc A U V).homology p) :
    homologyEquiv c hc A (U ⊓ V) p ((differenceCohomology c hc A U V p).hom x)=
      cohomologyRestriction c hc A (U ⊓ V) U inf_le_left p (pairCohomologyEquiv c hc A U V p x).1-
        cohomologyRestriction c hc A (U ⊓ V) V inf_le_right p (pairCohomologyEquiv c hc A U V p x).2 := by
  have he := congrArg (fun f : pairComplex c hc A U V ⟶ complex c hc A (U ⊓ V) ↦
      (HomologicalComplex.homologyMap f p).hom x)
    (difference_add_snd c hc A U V)
  rw [HomologicalComplex.homologyMap_add,HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp] at he
  have he' := congrArg (homologyEquiv c hc A (U ⊓ V) p) he
  change homologyEquiv c hc A (U ⊓ V) p
    ((differenceCohomology c hc A U V p).hom x+
      (HomologicalComplex.homologyMap (restrictionMap c hc A (U ⊓ V) V inf_le_right) p).hom
        ((HomologicalComplex.homologyMap (pairSnd c hc A U V) p).hom x))=
    homologyEquiv c hc A (U ⊓ V) p
      ((HomologicalComplex.homologyMap (restrictionMap c hc A (U ⊓ V) U inf_le_left) p).hom
        ((HomologicalComplex.homologyMap (pairFst c hc A U V) p).hom x)) at he'
  rw [map_add,homologyEquiv_restriction,homologyEquiv_restriction] at he'
  exact eq_sub_iff_add_eq.mpr he'

theorem diagonalOnQuotients_apply (p : ℕ) (x : Cohomology c hc A (U ⊔ V) p) :
    diagonalOnQuotients c hc A U V p x=
      (cohomologyRestriction c hc A U (U ⊔ V) le_sup_left p x,
       cohomologyRestriction c hc A V (U ⊔ V) le_sup_right p x) := by
  change pairCohomologyEquiv c hc A U V p
    ((diagonalCohomology c hc A U V p).hom ((homologyEquiv c hc A (U ⊔ V) p).symm x))=_
  rw [pairCohomologyEquiv_diagonal,LinearEquiv.apply_symm_apply]

theorem differenceOnQuotients_apply (p : ℕ) (x : Cohomology c hc A U p × Cohomology c hc A V p) :
    differenceOnQuotients c hc A U V p x=
      cohomologyRestriction c hc A (U ⊓ V) U inf_le_left p x.1-
        cohomologyRestriction c hc A (U ⊓ V) V inf_le_right p x.2 := by
  change homologyEquiv c hc A (U ⊓ V) p
    ((differenceCohomology c hc A U V p).hom ((pairCohomologyEquiv c hc A U V p).symm x))=_
  rw [homologyEquiv_difference,LinearEquiv.apply_symm_apply]

end ANNS.NativeOpenFlat
