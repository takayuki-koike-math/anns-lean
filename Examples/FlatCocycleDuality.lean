module

import ANNS.ChapterI.FlatLinearGroup

/-! I.8.50 from the concrete GL_r(C) Cousin data, with an automatically
chosen countable adapted cover. No native bundle or connection is input. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open ANNS FlatLinearGroup
open scoped ContDiff Manifold

variable {ι E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [SigmaCompactSpace M] {r : ℕ}
    (c : CousinData.Cocycle ι M (LinearGroup r)) (hc : c.IsFlat)

example (q : ℕ) [T2Space (c.nativeDeRham hc (adaptedCenters (E := E) c hc) (q+1))] :
    c.nativeCompactCohomology hc (adaptedCenters (E := E) c hc)
      ((Module.finrank ℝ E : ℕ)-(q : ℤ)) ≃ₗ[ℂ]
      StrongDual ℂ (c.nativeDeRham hc (adaptedCenters (E := E) c hc) q) :=
  c.nativeCompactDuality hc _ q

example (q : ℕ) [FiniteDimensional ℂ (c.nativeDeRham hc (adaptedCenters (E := E) c hc) q)]
    [FiniteDimensional ℂ (c.nativeDeRham hc (adaptedCenters (E := E) c hc) (q+1))] :
    Module.finrank ℂ (c.nativeCompactCohomology hc (adaptedCenters (E := E) c hc)
      ((Module.finrank ℝ E : ℕ)-(q : ℤ)))=
      Module.finrank ℂ (c.nativeDeRham hc (adaptedCenters (E := E) c hc) q) :=
  c.nativeCompact_finrank hc _ q
