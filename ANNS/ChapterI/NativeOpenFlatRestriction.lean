module

public import ANNS.ChapterI.NativeOpenFlatCohomology
public import ANNS.ChapterI.NonnegativeCohomologyMaps
public import ANNS.ChapterI.NonnegativeCohomologyEquiv
public import ANNS.ChapterI.NonnegativeCohomologyHomology

/-! # Actual restriction maps on native open flat cohomology -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeOpenFlat
open BundleConnection.Primal

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))


def cohomologyRestriction (U V : Opens M) (h : U ≤ V) (p : ℕ) :
    Cohomology c hc A V p →ₗ[ℂ] Cohomology c hc A U p :=
  NonnegativeCohomology.cohomologyMap (d c hc A V) (d_square c hc A V)
    (d c hc A U) (d_square c hc A U)
    (fun _ ↦ Open.restriction A U V h)
    (fun _ α ↦ Open.restriction_d A (c.nativePrimalConnection hc A) U V h α) p

theorem cohomologyRestriction_classOf (U V : Opens M) (h : U ≤ V) (p : ℕ)
    (α : NonnegativeCohomology.cycles (d c hc A V) p) :
    cohomologyRestriction c hc A U V h p
      (NonnegativeCohomology.classOf _ (d_square c hc A V) p α)=
        NonnegativeCohomology.classOf _ (d_square c hc A U) p
          (NonnegativeCohomology.cyclesMap (d c hc A V) (d c hc A U)
            (fun _ ↦ Open.restriction A U V h)
            (fun _ β ↦ Open.restriction_d A (c.nativePrimalConnection hc A) U V h β) p α) := rfl

theorem cohomologyRestriction_refl (U : Opens M) (p : ℕ) (x : Cohomology c hc A U p) :
    cohomologyRestriction c hc A U U le_rfl p x=x := by
  refine Quotient.inductionOn x (fun α ↦ ?_)
  change Submodule.Quotient.mk _=Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  exact Open.restriction_refl A U α.val

theorem cohomologyRestriction_comp (U V W : Opens M) (hUV : U ≤ V) (hVW : V ≤ W)
    (p : ℕ) (x : Cohomology c hc A W p) :
    cohomologyRestriction c hc A U V hUV p (cohomologyRestriction c hc A V W hVW p x)=
      cohomologyRestriction c hc A U W (hUV.trans hVW) p x := by
  refine Quotient.inductionOn x (fun α ↦ ?_)
  change Submodule.Quotient.mk _=Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  exact Open.restriction_comp A U V W hUV hVW α.val

end ANNS.NativeOpenFlat
