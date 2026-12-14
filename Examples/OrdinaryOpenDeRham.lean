import ANNS.ChapterI.SingularFullChartComparison

/-! I.8.54: arbitrary coordinate domains, including noncontractible opens. -/

open TopologicalSpace
noncomputable section

def puncturedPlane : Opens (Fin 2 → ℝ) := ⟨{0}ᶜ,isClosed_singleton.isOpen_compl⟩

example (p : ℕ) : ANNS.OpenDeRham.Cohomology (F := ℂ) puncturedPlane p ≃ₗ[ℂ]
    ANNS.AlgebraicTopology.SingularCohomology puncturedPlane ℂ p :=
  ANNS.SmallSingular.deRhamOrdinaryOpenEquiv puncturedPlane p

example (W : Opens (Fin 3 → ℝ)) (p : ℕ) :
    ANNS.OpenDeRham.Cohomology (F := Fin 4 → ℂ) W p ≃ₗ[ℂ]
      ANNS.AlgebraicTopology.SingularCohomology W (Fin 4 → ℂ) p :=
  ANNS.SmallSingular.deRhamOrdinaryOpenEquiv W p

example (p : ℕ) : ANNS.OpenDeRham.Cohomology (F := ℂ) (⊥ : Opens ℝ) p ≃ₗ[ℂ]
    ANNS.AlgebraicTopology.SingularCohomology (⊥ : Opens ℝ) ℂ p :=
  ANNS.SmallSingular.deRhamOrdinaryOpenEquiv ⊥ p
