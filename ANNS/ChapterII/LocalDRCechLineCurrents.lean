module

public import ANNS.ChapterII.LocalDRCechScalar
public import ANNS.ChapterII.LocalDRFormula86

/-! # ANNS II.3.82–83. The composite from singular cohomology through Čech cohomology to scalar currents. -/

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

open OrderedCech.Comparison NativeIdentityCanonical Bundle
open scoped ContDiff Manifold
variable {M : TopCat.{0}} {n : ℕ}
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (O : OrientedAtlasIntegral.OrientedCover (atlas M 1 (Fin n → ℝ)).chart)
    (K : CompactExhaustion M)
    (D : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

def example_3_82_currents (q : ℕ) :
    Hs (GX M ℂ) q ≃+ ManifoldCurrents.GeometricCohomology D K n q :=
  (constantCohomology M q).symm.trans
    (scalarCurrents (cocycle M 1) (flat M 1) (atlas M 1 (Fin n → ℝ)) O K
      (transitions M 1) D q).toAddEquiv

theorem example_3_82_chain (q : ℕ) (z : AlgebraicTopology.SingularCohomology M ℂ q) :
    example_3_82_currents O K D q (globalMap (GX M ℂ) q (example_3_82_cech D q z)) =
      formula86_currents (cocycle M 1) (flat M 1) (atlas M 1 (Fin n → ℝ)) O K
        (transitions M 1) D q z := by
  obtain ⟨x,rfl⟩ := (constantsSingular (cocycle M 1) (flat M 1) (atlas M 1 (Fin n → ℝ))
    (transitions M 1) D q).surjective z
  rw [example_3_82_compare,formula86_commutes,example_3_82_singular,example_3_82_currents,
    AddEquiv.trans_apply,AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
  exact congrArg (scalarCurrents (cocycle M 1) (flat M 1) (atlas M 1 (Fin n → ℝ)) O K
    (transitions M 1) D q) ((constantsSingular (cocycle M 1) (flat M 1)
      (atlas M 1 (Fin n → ℝ)) (transitions M 1) D q).symm_apply_apply x)

theorem example_3_82_integration (q : ℕ) (x : ManifoldDeRham.Cohomology D q) :
    example_3_82_currents O K D q
      (globalMap (GX M ℂ) q (example_3_82_cech D q (example_3_82_forms D q x))) =
      formula86 (cocycle M 1) (flat M 1) (atlas M 1 (Fin n → ℝ)) O K
        (transitions M 1) D q x := by
  rw [example_3_82_chain,formula86_currents,example_3_82_forms,
    LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]

end ANNS.ChapterII.LocalDeRham
