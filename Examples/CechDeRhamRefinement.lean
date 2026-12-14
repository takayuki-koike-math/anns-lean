import ANNS.ChapterI.CechDeRhamRefinementFunctor
import ANNS.ChapterI.CechDeRhamFirstTotal

open Set TopologicalSpace ANNS.CechDeRham
noncomputable section

variable {n : ℕ} {ι κ : Type*} (U : ι → Opens (Fin n → ℝ))
    (V : κ → Opens (Fin n → ℝ)) (R : Refinement U V)

example (hU : ∀ t : Fin 2 → ι,IsPreconnected (intersection U t : Set (Fin n → ℝ)))
    (hV : ∀ t : Fin 2 → κ,IsPreconnected (intersection V t : Set (Fin n → ℝ)))
    (hCU : ∀ t : Fin 1 → ι,(intersection U t : Set (Fin n → ℝ)).Nonempty →
      ContractibleSpace (intersection U t))
    (hCV : ∀ t : Fin 1 → κ,(intersection V t : Set (Fin n → ℝ)).Nonempty →
      ContractibleSpace (intersection V t))
    (q : ANNS.OpenDeRham.Cohomology (F := ℂ) (ambient U) 1) :
    R.constantH1 (F := ℂ) (firstCohomologyGoodCoverEquiv (F := ℂ) U hU hCU q)=
      firstCohomologyGoodCoverEquiv (F := ℂ) V hV hCV (R.globalCohomology 1 q) :=
  R.firstComparison_natural hU hV hCU hCV q

example (hU : ∀ t : Fin 2 → ι,IsPreconnected (intersection U t : Set (Fin n → ℝ)))
    (hC : ∀ t : Fin 1 → ι,(intersection U t : Set (Fin n → ℝ)).Nonempty →
      ContractibleSpace (intersection U t))
    (hU₀ : ∀ t : Fin 1 → ι,IsPreconnected (intersection U t : Set (Fin n → ℝ))) :
    firstCohomologyComparison (F := ℂ) U hU hC hU₀=
      (globalFirstTotalEquiv U).trans (constantFirstTotalEquiv U hU hC hU₀).symm :=
  firstComparison_via_total U hU hC hU₀
