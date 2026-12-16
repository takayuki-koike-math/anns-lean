import ANNS.ChapterII.SmoothChernClass

open CategoryTheory TopologicalSpace ANNS.ChapterII OrderedCech OrderedCech.Comparison SmoothExponentialSequence
noncomputable section
attribute [local instance] has_ext

open scoped ContDiff Manifold
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : TopCat.{0}) [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]

-- Recover the unique smooth class over a continuous class.
example (w : Hs (ExponentialSequence.units M) 1) :
    ∃! z : Hs (units E M) 1, Sheaf.H.map (forgetUnits E M) 1 z = w := by
  exact (forget_bijective E M 0).existsUnique w

example (z : Hs (units E M) 1) :
    connectingS (ExponentialSequence.sequence_exact M) 1 (example_3_87 E M z) =
      deltaExp E M 0 z := firstChern_forget E M z
