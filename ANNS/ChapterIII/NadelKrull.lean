module

public import ANNS.ChapterI.CommutativeAlgebra
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # ANNS III.2.134. Passing from all finite jets to the ideal using I.5.15 -/

@[expose] public section
noncomputable section

namespace ANNS.ChapterIII.ComplexGeometry.Multiplier

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

theorem of_all_jets (J : Ideal R) (z : R)
    (h : ∀ s : ℕ, ∃ f ∈ J, z - f ∈ IsLocalRing.maximalIdeal R ^ (s+1)) :
    z ∈ J := by
  let m := IsLocalRing.maximalIdeal R
  have hk : (⨅ s : ℕ, m ^ s • ⊤ : Submodule R (R ⧸ J)) = ⊥ :=
    ANNS.ChapterI.theorem_5_15_local m (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← Submodule.mem_bot R, ← hk, Submodule.mem_iInf]
  intro s
  obtain ⟨f,hf,hd⟩ := h s
  have ht : z - f ∈ m ^ s := Ideal.pow_le_pow_right (Nat.le_succ s) hd
  have hc : (z - f) • (1 : R ⧸ J) ∈ m ^ s • (⊤ : Submodule R (R ⧸ J)) :=
    Submodule.smul_mem_smul ht (Submodule.mem_top)
  rw [Algebra.smul_def, mul_one] at hc
  change Ideal.Quotient.mk J (z - f) ∈ _ at hc
  rwa [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hf, sub_zero] at hc

end ANNS.ChapterIII.ComplexGeometry.Multiplier
