module

public import ANNS.ChapterII.UnderlyingGlobal
public import ANNS.ChapterII.LocalDRConstantSheaf
public import ANNS.ChapterII.LocalDRPeriods
public import ANNS.ChapterI.NativeIdentityCanonicalAtlas

/-! # ANNS II.3.82–83. The constant-sheaf, Čech and singular groups without triangulation. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext

open OrderedCech.Comparison
variable (M : TopCat.{0})

def constantCohomology (q : ℕ) :
    (H M q).obj (constants M) ≃+ Hs (GX M ℂ) q :=
  Underlying.via (constants M) (constantIso M) q

section

variable [T2Space M] [ParacompactSpace M]

def constantCech (q : ℕ) :
    Global (GX M ℂ) q ≃+ (H M q).obj (constants M) :=
  (Underlying.fromGlobal _ q).trans (constantCohomology M q).symm

theorem constantCech_compare (q : ℕ) (z : Global (GX M ℂ) q) :
    constantCohomology M q (constantCech M q z) = globalMap (GX M ℂ) q z :=
  (constantCohomology M q).apply_symm_apply _

end

open NativeIdentityCanonical Bundle
open scoped ContDiff Manifold
variable {M : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

def example_3_82_forms (q : ℕ) :
    ManifoldDeRham.Cohomology D q ≃ₗ[ℂ] AlgebraicTopology.SingularCohomology M ℂ q :=
  (formula86_forms (cocycle M 1) (flat M 1) (atlas M 1 E) (transitions M 1) D q).symm

def example_3_82_singular (q : ℕ) :
    AlgebraicTopology.SingularCohomology M ℂ q ≃+ Hs (GX M ℂ) q :=
  (constantsSingular (cocycle M 1) (flat M 1) (atlas M 1 E) (transitions M 1) D q).symm.toAddEquiv.trans
    (constantCohomology M q)

def example_3_82_cech (q : ℕ) :
    AlgebraicTopology.SingularCohomology M ℂ q ≃+ Global (GX M ℂ) q := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  exact (example_3_82_singular D q).trans (Underlying.fromGlobal _ q).symm

theorem example_3_82_compare (q : ℕ) (z : AlgebraicTopology.SingularCohomology M ℂ q) :
    globalMap (GX M ℂ) q (example_3_82_cech D q z) = example_3_82_singular D q z := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  exact (Underlying.fromGlobal (GX M ℂ) q).apply_symm_apply _

theorem example_3_82_leg {ι : Type} {U : ι → Opens M} (h : iSup U = ⊤) (q : ℕ)
    (z : OrderedCech.Comparison.Hc (GX M ℂ) U q) :
    (example_3_82_cech D q).symm (OrderedCech.leg (GX M ℂ).obj q h z) =
      (example_3_82_singular D q).symm (kappa (GX M ℂ) q h z) := by
  apply (example_3_82_singular D q).injective
  rw [← example_3_82_compare,AddEquiv.apply_symm_apply,global_apply,AddEquiv.apply_symm_apply]

end ANNS.ChapterII.LocalDeRham
