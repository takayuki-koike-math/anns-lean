module

public import ANNS.ChapterI.IntegralSmoothGeneralComparison
public import ANNS.ChapterI.SimplicialArbitraryCoefficients

/-! # Actual smooth/ordinary comparison with every abelian coefficient group

This applies to all smooth manifolds and all open subsets. The maps are
the literal restrictions of ordinary cochains, without a divisibility,
torsion-freeness, good-cover, or triangulation hypothesis.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

namespace ANNS.Integral.SmoothSingular
open ANNS.SmoothSingular ANNS.Integral.SimplicialCochains

universe u v w
variable (F : Type w) [AddCommGroup F]
    (E : Type v) (M : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem arbitrary_open_restriction_bijective (W : Opens M) (q : ℕ) :
    Function.Bijective (cohomologyPullback F (ordinarySubsetMap (E := E) (W : Set M)) q) :=
  cohomologyPullback_bijective_arbitrary F _ (integer_open_homology_bijective E M W) q

theorem arbitrary_restriction_bijective (q : ℕ) :
    Function.Bijective (cohomologyPullback F (subcomplex E M).ι q) :=
  cohomologyPullback_bijective_arbitrary F _ (integer_homology_bijective E M) q

def arbitraryOrdinaryEquiv (q : ℕ) :
    Cohomology (SmallSingular.singular M) F q ≃ₗ[ℤ] Cohomology (simplicial E M) F q :=
  LinearEquiv.ofBijective (cohomologyPullback F (subcomplex E M).ι q)
    (arbitrary_restriction_bijective F E M q)

theorem arbitraryOrdinaryEquiv_apply (q : ℕ) (x : Cohomology (SmallSingular.singular M) F q) :
    arbitraryOrdinaryEquiv F E M q x=cohomologyPullback F (subcomplex E M).ι q x := rfl

end ANNS.Integral.SmoothSingular
