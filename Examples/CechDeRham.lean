import ANNS.ChapterI.CechDeRhamColumns
import ANNS.ChapterI.CechDeRhamAugmentation
import ANNS.ChapterI.CechDeRhamConstantDifferential
import ANNS.ChapterI.CechDeRhamTotal

open Set TopologicalSpace
open ANNS.CechDeRham
noncomputable section

variable {n : ℕ} {ι : Type*} (U : ι → Opens (Fin n → ℝ))

example (p q : ℕ) :
    (coboundary (F := ℂ) U p q).range=(coboundary U p (q+1)).ker := row_exact U p q

example (p q : ℕ) (hU : ∀ t : Fin (q+1) → ι,(intersection U t : Set (Fin n → ℝ)).Nonempty →
    ContractibleSpace (intersection U t)) :
    (differential (F := ℂ) U p q).range=(differential U (p+1) q).ker := column_exact U q hU p

example (p : ℕ) : ANNS.OpenEuclideanForms.Space (F := ℂ) (ambient U) p ≃ₗ[ℂ]
    (coboundary (F := ℂ) U p 0).ker := augmentationEquiv U p

example (q : ℕ) (hU : ∀ t : Fin (q+1) → ι,IsPreconnected (intersection U t : Set (Fin n → ℝ))) :
    (differential (F := ℂ) U 0 q).ker ≃ₗ[ℂ] ConstantCochain (F := ℂ) U q := columnZeroEquiv U q hU

example (p q : ℕ) : Subsingleton (Cochain (E := ℝ) (F := ℂ)
    (fun i : Fin 0 ↦ i.elim0) p q) := inferInstance
