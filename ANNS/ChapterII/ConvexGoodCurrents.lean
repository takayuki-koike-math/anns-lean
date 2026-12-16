module

public import ANNS.ChapterII.ConvexGoodDeRham
public import ANNS.ChapterI.NativeIdentityCurrentSingular
public import ANNS.ChapterI.NativeIdentityCanonicalAtlas

/-! # II.3.82. The oriented current group

Use the actual geometric cohomology of the LF-current complex for the
canonical rank-one identity system. Its period isomorphism is the one
constructed for I.8.55. The geometric convention includes degrees above
dimension, where the two groups vanish.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison

open Comparison ANNS.Integral

universe u v

variable {X Y : TopCat.{u}} {ι : Type u} {U : ι → Opens X} {n : ℕ}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F]

open scoped ContDiff Manifold
open ANNS.SimplicialStars ANNS.NativeIdentityCanonical Bundle

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000

variable {M : TopCat.{0}} {d : ℕ} [ChartedSpace (Fin d → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin d → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {J : Type} (T : Triangulation M J)

abbrev scalarCurrentGroup (K : CompactExhaustion M) (q : ℕ) :=
  FlatBundleCurrents.GeometricCohomology (atlas M 1 (Fin d → ℝ))
    ((cocycle M 1).nativeConnection (flat M 1) (atlas M 1 (Fin d → ℝ)))
    ((cocycle M 1).nativeConnection_parallel (flat M 1) (atlas M 1 (Fin d → ℝ))) K d q

variable (O : OrientedAtlasIntegral.OrientedCover (atlas M 1 (Fin d → ℝ)).chart)
    (K : CompactExhaustion M)

def currentPeriod (q : ℕ) : scalarCurrentGroup (d := d) K q ≃+
    ANNS.AlgebraicTopology.SingularCohomology M ℂ q := by
  let D := (SmoothBundle.nonempty_adaptedCenters (E := Fin d → ℝ)
    (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))).some
  exact (NativeIdentityFlat.geometricCurrentOrdinaryEquiv
    (cocycle M 1) (flat M 1) (atlas M 1 (Fin d → ℝ)) (transitions M 1) O K D q).toAddEquiv

def example_3_82_currents (q : ℕ) :
    Hs (GX M ℂ) q ≃+ scalarCurrentGroup (d := d) K q :=
  (proposition_3_81_sheaf T ℂ q).trans (currentPeriod O K q).symm

theorem example_3_82_currents_period (q : ℕ) (x : Hs (GX M ℂ) q) :
    currentPeriod O K q (example_3_82_currents T O K q x) = proposition_3_81_sheaf T ℂ q x :=
  (currentPeriod O K q).apply_symm_apply _

/-- The composite from de Rham to currents through global Čech and sheaf
cohomology gives exactly the original period after passage to singular classes. -/
theorem example_3_82_chain (q : ℕ)
    (x : ANNS.Hypersurface.H (Fin d → ℝ) (⊤ : Opens M) q) :
    currentPeriod O K q (example_3_82_currents T O K q
      (globalMap (GX M ℂ) q (example_3_82_cech (Fin d → ℝ) T q x))) =
        ANNS.Hypersurface.globalOrdinary (Fin d → ℝ) q x := by
  rw [example_3_82_currents_period,example_3_82_compare,example_3_82_period]

/-- For a fixed orientation and exhaustion the composition does not depend
on the triangulations used to insert the sheaf and Čech groups. -/
theorem example_3_82_chain_independent {J' : Type} (T' : Triangulation M J') (q : ℕ)
    (x : ANNS.Hypersurface.H (Fin d → ℝ) (⊤ : Opens M) q) :
    example_3_82_currents T O K q
      (globalMap (GX M ℂ) q (example_3_82_cech (Fin d → ℝ) T q x)) =
    example_3_82_currents T' O K q
      (globalMap (GX M ℂ) q (example_3_82_cech (Fin d → ℝ) T' q x)) := by
  apply (currentPeriod O K q).injective
  rw [example_3_82_chain,example_3_82_chain]

end ANNS.ChapterII.OrderedCech.TopologicalComparison
