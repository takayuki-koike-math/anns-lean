module

public import ANNS.ChapterI.NativeFlatQuotientNaturality

/-! # Naturality of the de Rham connecting map when both open sets shrink -/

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



local instance flatShrinkSpaceAdd (W : Opens M) : ∀ p,AddCommGroup (Open.Space A W p) := fun _ ↦ inferInstance
local instance flatShrinkSpaceModule (W : Opens M) : ∀ p,Module ℂ (Open.Space A W p) := fun _ ↦ inferInstance
local instance flatShrinkCycleAdd (W : Opens M) (p : ℕ) :
    AddCommGroup (NonnegativeCohomology.cycles (d c hc A W) p) :=
  (NonnegativeCohomology.cycles (d c hc A W) p).addCommGroup
local instance flatShrinkCycleModule (W : Opens M) (p : ℕ) :
    Module ℂ (NonnegativeCohomology.cycles (d c hc A W) p) :=
  (NonnegativeCohomology.cycles (d c hc A W) p).module
local instance flatShrinkAdd (W : Opens M) (p : ℕ) : AddCommGroup (Cohomology c hc A W p) :=
  Submodule.Quotient.addCommGroup _
local instance flatShrinkModule (W : Opens M) (p : ℕ) : Module ℂ (Cohomology c hc A W p) :=
  Submodule.Quotient.module _

variable {U V U' V' : Opens M} (hu : U' ≤ U) (hv : V' ≤ V)

def pairShrink : pairComplex c hc A U V ⟶ pairComplex c hc A U' V' :=
  CochainComplex.ofHom (fun _ ↦ ModuleCat.ofHom
    ((Open.restriction A U' U hu).prodMap (Open.restriction A V' V hv))) (fun p ↦ by
      simp only [pairComplex,CochainComplex.of_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro α
      exact Prod.ext (Open.restriction_d A (c.nativePrimalConnection hc A) U' U hu α.1).symm
        (Open.restriction_d A (c.nativePrimalConnection hc A) V' V hv α.2).symm)

def shortShrink : shortComplex c hc A U V ⟶ shortComplex c hc A U' V' := by
  refine ⟨restrictionMap c hc A (U' ⊔ V') (U ⊔ V) (sup_le_sup hu hv),pairShrink c hc A hu hv,
    restrictionMap c hc A (U' ⊓ V') (U ⊓ V) (inf_le_inf hu hv),?_,?_⟩
  · apply HomologicalComplex.Hom.ext
    funext p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    apply Prod.ext
    · exact (Open.restriction_comp A U' (U' ⊔ V') (U ⊔ V) le_sup_left (sup_le_sup hu hv) α).trans
        (Open.restriction_comp A U' U (U ⊔ V) hu le_sup_left α).symm
    · exact (Open.restriction_comp A V' (U' ⊔ V') (U ⊔ V) le_sup_right (sup_le_sup hu hv) α).trans
        (Open.restriction_comp A V' V (U ⊔ V) hv le_sup_right α).symm
  · apply HomologicalComplex.Hom.ext
    funext p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    change Open.restriction A (U' ⊓ V') U' inf_le_left (Open.restriction A U' U hu α.1)-
      Open.restriction A (U' ⊓ V') V' inf_le_right (Open.restriction A V' V hv α.2)=
      Open.restriction A (U' ⊓ V') (U ⊓ V) (inf_le_inf hu hv)
        (Open.restriction A (U ⊓ V) U inf_le_left α.1-Open.restriction A (U ⊓ V) V inf_le_right α.2)
    rw [map_sub,Open.restriction_comp,Open.restriction_comp,Open.restriction_comp,Open.restriction_comp]

variable [T2Space M] [SigmaCompactSpace M]

theorem connectingOnQuotients_shrink (p : ℕ) (x : Cohomology c hc A (U ⊓ V) p) :
    connectingOnQuotients c hc A U' V' p
      (cohomologyRestriction c hc A (U' ⊓ V') (U ⊓ V) (inf_le_inf hu hv) p x)=
    cohomologyRestriction c hc A (U' ⊔ V') (U ⊔ V) (sup_le_sup hu hv) (p+1)
      (connectingOnQuotients c hc A U V p x) := by
  obtain ⟨y,rfl⟩ := (homologyEquiv c hc A (U ⊓ V) p).surjective x
  rw [← homologyEquiv_restriction]
  let a := HomologicalComplex.homologyMap
    (restrictionMap c hc A (U' ⊓ V') (U ⊓ V) (inf_le_inf hu hv)) p
  let b := HomologicalComplex.homologyMap
    (restrictionMap c hc A (U' ⊔ V') (U ⊔ V) (sup_le_sup hu hv)) (p+1)
  have H : (connecting c hc A U' V' p).hom (a.hom y)=b.hom ((connecting c hc A U V p).hom y) :=
    congrArg (fun f ↦ ModuleCat.Hom.hom f y)
      (connecting_naturality c hc A U V (shortShrink c hc A hu hv) p)
  change homologyEquiv c hc A (U' ⊔ V') (p+1)
    ((connecting c hc A U' V' p).hom ((homologyEquiv c hc A (U' ⊓ V') p).symm
      (homologyEquiv c hc A (U' ⊓ V') p (a.hom y))))=
    cohomologyRestriction c hc A (U' ⊔ V') (U ⊔ V) _ (p+1)
      (homologyEquiv c hc A (U ⊔ V) (p+1) ((connecting c hc A U V p).hom
        ((homologyEquiv c hc A (U ⊓ V) p).symm (homologyEquiv c hc A (U ⊓ V) p y))))
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,H]
  exact homologyEquiv_restriction c hc A _ _ _ _ _

end ANNS.NativeOpenFlat
