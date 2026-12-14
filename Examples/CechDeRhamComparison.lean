import ANNS.ChapterI.CechDeRhamZeroComparison

open Set TopologicalSpace ANNS.CechDeRham
noncomputable section

variable {n : ℕ} {ι : Type*} (U : ι → Opens (Fin n → ℝ))

example (hU : ∀ t : Fin 1 → ι,IsPreconnected (intersection U t : Set (Fin n → ℝ))) :
    ANNS.OpenDeRham.Cohomology (F := ℂ) (ambient U) 0 ≃ₗ[ℂ]
      (constantCoboundary (F := ℂ) U 0).ker := zeroCohomologyComparison U hU

example (hU : ∀ t : Fin 2 → ι,IsPreconnected (intersection U t : Set (Fin n → ℝ)))
    (hC : ∀ t : Fin 1 → ι,(intersection U t : Set (Fin n → ℝ)).Nonempty →
      ContractibleSpace (intersection U t)) :
    ANNS.OpenDeRham.Cohomology (F := ℂ) (ambient U) 1 ≃ₗ[ℂ] ConstantH1 (F := ℂ) U :=
  firstCohomologyGoodCoverEquiv U hU hC

example (hU : ∀ t : Fin 2 → ι,IsPreconnected (intersection U t : Set (Fin n → ℝ)))
    (hC : ∀ t : Fin 1 → ι,(intersection U t : Set (Fin n → ℝ)).Nonempty →
      ContractibleSpace (intersection U t))
    (a : ANNS.OpenDeRham.cycles (F := ℂ) (ambient U) 1) (u : Cochain (F := ℂ) U 0 0)
    (hu : differential U 0 0 u=augmentation U 1 a.val)
    (c : ConstantCyclesOne (F := ℂ) U) (hc : constantCochain U 1 c.val= -coboundary U 0 0 u) :
    firstCohomologyGoodCoverEquiv (F := ℂ) U hU hC (ANNS.OpenDeRham.classOf (ambient U) 1 a)=
      Submodule.Quotient.mk c :=
  firstCohomologyComparison_local_primitives U hU hC (intersection_preconnected_of_contractible U hC)
    a u hu c hc
