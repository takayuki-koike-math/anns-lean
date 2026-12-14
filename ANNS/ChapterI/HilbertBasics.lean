module

public import ANNS.ChapterI.ContinuousDual
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! # ANNS I.6.13–14: Hilbert sums, projections and Riesz representation

ANNS uses an inner product linear in the first variable, while mathlib uses the
second variable. `ANNS.Hilbert.innerANNS` records this convention explicitly.
-/

@[expose] public section

open scoped InnerProductSpace

namespace ANNS.Hilbert

/-- The Hilbert direct sum, with the square-sum norm of I.6.13. -/
abbrev Sum (H K : Type*) := WithLp 2 (H × K)

/-- ANNS's first-linear inner product, in terms of mathlib's second-linear one. -/
def innerANNS {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x y : H) : ℂ :=
  inner ℂ y x

end ANNS.Hilbert

namespace ANNS.ChapterI

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- I.6.13: the inner product on the Hilbert direct sum. -/
theorem remark_6_13_inner (x y : Hilbert.Sum H K) :
    Hilbert.innerANNS x y = Hilbert.innerANNS (WithLp.ofLp x).1 (WithLp.ofLp y).1 +
      Hilbert.innerANNS (WithLp.ofLp x).2 (WithLp.ofLp y).2 := rfl

omit [InnerProductSpace ℂ H] [InnerProductSpace ℂ K] in
/-- I.6.13: the Hilbert direct sum is complete. -/
theorem remark_6_13_complete [CompleteSpace H] [CompleteSpace K] :
    CompleteSpace (Hilbert.Sum H K) := inferInstance

/-- The first Hilbert-space fact before I.6.13: every orthogonal complement is closed. -/
theorem hilbert_6_13_orthogonal_closed (M : Submodule ℂ H) :
    IsClosed (Mᗮ : Set H) := M.isClosed_orthogonal

/-- The orthogonal decomposition is an isometric isomorphism with the Hilbert direct sum. -/
noncomputable def hilbert_6_13_decomposition [CompleteSpace H] (M : Submodule ℂ H)
    (hM : IsClosed (M : Set H)) : H ≃ₗᵢ[ℂ] Hilbert.Sum M Mᗮ := by
  let : CompleteSpace M := hM.completeSpace_coe
  exact M.orthogonalDecomposition

/-- The bounded orthogonal projection onto a closed subspace. -/
noncomputable def hilbert_6_13_projection [CompleteSpace H] (M : Submodule ℂ H)
    (hM : IsClosed (M : Set H)) : H →L[ℂ] M := by
  let : CompleteSpace M := hM.completeSpace_coe
  exact M.orthogonalProjectionOnto

/-- The norm of the orthogonal projection is at most one. -/
theorem hilbert_6_13_projection_norm [CompleteSpace H] (M : Submodule ℂ H)
    (hM : IsClosed (M : Set H)) : ‖hilbert_6_13_projection M hM‖ ≤ 1 := by
  let : CompleteSpace M := hM.completeSpace_coe
  exact M.orthogonalProjectionOnto_norm_le

/-- Riesz representation, including the conjugate-linearity, isometry and bijectivity. -/
noncomputable def hilbert_6_13_riesz [CompleteSpace H] : H ≃ₗᵢ⋆[ℂ] StrongDual ℂ H :=
  InnerProductSpace.toDual ℂ H

/-- The Riesz map sends `y` to the functional `x ↦ ⟨x,y⟩` in ANNS's convention. -/
theorem hilbert_6_13_riesz_apply [CompleteSpace H] (x y : H) :
    hilbert_6_13_riesz y x = Hilbert.innerANNS x y := rfl

/-- I.6.14: Riesz representation identifies orthogonal complements with dual annihilators. -/
theorem remark_6_14 [CompleteSpace H] (M : Submodule ℂ H) :
    hilbert_6_13_riesz '' (Mᗮ : Set H) = (Dual.annihilator M : Set (StrongDual ℂ H)) := by
  ext φ
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (M.mem_orthogonal' x).mp hx
  · intro hφ
    refine ⟨hilbert_6_13_riesz.symm φ, ?_, hilbert_6_13_riesz.apply_symm_apply φ⟩
    apply (M.mem_orthogonal' _).mpr
    intro x hx
    change inner ℂ ((InnerProductSpace.toDual ℂ H).symm φ) x = 0
    rw [InnerProductSpace.toDual_symm_apply]
    exact hφ x hx

end ANNS.ChapterI
