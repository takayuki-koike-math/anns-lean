module

public import ANNS.ChapterI.CechDeRhamComplex
public import ANNS.ChapterI.ContractibleOpenDeRham

/-! # Exact columns on a contractible-intersection cover

Every positive-degree closed cochain has actual componentwise smooth
primitives. The input concerns only topological contractibility of the
nonempty intersections; the smooth contractions and primitives are proved
by the existing relative approximation and de Rham homotopy theorems.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.CechDeRham
open OpenEuclideanForms

variable {E ι F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [CompleteSpace F] (U : ι → Opens E) (q : ℕ)
    (hU : ∀ t : Fin (q+1) → ι,(intersection U t : Set E).Nonempty →
      ContractibleSpace (intersection U t))

include hU in
theorem column_primitive (p : ℕ) (c : Cochain (F := F) U (p+1) q)
    (hc : differential U (p+1) q c=0) :
    ∃ b : Cochain (F := F) U p q,differential U p q b=c := by
  have h : ∀ t : Fin (q+1) → ι,∃ b : Space (F := F) (intersection U t) p,
      d (intersection U t) b=c t := by
    intro t
    by_cases hn : (intersection U t : Set E).Nonempty
    · let := hU t hn
      exact contractible_primitive (intersection U t) (c t) (congrFun hc t)
    · exact ⟨0,(map_zero _).trans (empty_component U (p+1) q c t hn).symm⟩
  choose b hb using h
  exact ⟨b,funext hb⟩

include hU in
theorem column_exact (p : ℕ) :
    (differential (F := F) U p q).range=(differential U (p+1) q).ker := by
  ext c
  constructor
  · rintro ⟨b,rfl⟩
    exact LinearMap.congr_fun (differential_square U p q) b
  · intro hc
    exact column_primitive U q hU p c hc

end ANNS.CechDeRham
