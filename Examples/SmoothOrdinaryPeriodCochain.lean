module

import ANNS.ChapterI.SmoothSingularPeriodCochain

/-! Actual smooth simplices, their ordinary inclusion, and the integral cochain. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Bundle
open scoped ContDiff Manifold Simplicial
open ANNS

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

example (n : ℕ) : SimplexCurrents.simplex n ≃ₜ Convexity.StdSimplex ℝ (Fin (n+1)) :=
  SimplexCurrents.standardHomeomorph n

example (n : ℕ) (σ : SmoothSingular.Simplex E M (n+1)) (i : Fin (n+2)) :
    SmoothSingular.ordinary (SmoothSingular.face σ i)=
      (SmallSingular.singular M).δ i (SmoothSingular.ordinary σ) :=
  SmoothSingular.ordinary_face σ i

example (p : ℕ) (η : ManifoldDeRham.Space A p) (σ : SmoothSingular.Simplex E M p) :
    SmoothSingular.periodCochain A p η (SmoothSingular.toSimplicial σ)=SmoothSingular.current A σ η :=
  SmoothSingular.periodCochain_apply A p η σ

example (p : ℕ) (η : ManifoldDeRham.Space A p) :
    SmoothSingular.periodCochain A (p+1) (ManifoldDeRham.d A p η)=
      SimplicialCochains.differential (SmoothSingular.simplicial E M) ℂ p
        (SmoothSingular.periodCochain A p η) :=
  SmoothSingular.periodCochain_d A p η
