module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Filtration

/-! # ANNS IV.2.14. Adic errors of finite vectors and closed submodules -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {ι : Type*}

theorem vector_mem [Fintype ι] (I : Ideal R) (x : ι → R) :
    x ∈ I • (⊤ : Submodule R (ι → R)) ↔ ∀ i, x i ∈ I := by
  constructor
  · intro hx i
    induction hx using Submodule.smul_induction_on' with
    | smul r hr y _ => exact I.mul_mem_right (y i) hr
    | add x _ y _ ha hb => exact I.add_mem ha hb
  · intro hx
    let e (i j : ι) : R := if i = j then 1 else 0
    have h : x = ∑ i, x i • e i := by
      funext j
      simp [e,Finset.sum_apply]
    rw [h]
    exact sum_mem fun i _ => Submodule.smul_mem_smul (hx i) Submodule.mem_top

theorem closed [IsNoetherianRing R] [Module.Finite R M] (I : Ideal R) [IsAdicComplete I R]
    (N : Submodule R M) (x : M)
    (h : ∀ n : ℕ, ∃ y ∈ N, x - y ∈ I ^ n • (⊤ : Submodule R M)) : x ∈ N := by
  suffices N.mkQ x ∈ (⊥ : Submodule R (M ⧸ N)) from (Submodule.Quotient.mk_eq_zero N).mp this
  rw [← Ideal.iInf_pow_smul_eq_bot_of_le_jacobson I (IsAdicComplete.le_jacobson I),
    Submodule.mem_iInf]
  intro n
  obtain ⟨y,hy,he⟩ := h n
  have t : N.mkQ x ∈ Submodule.map N.mkQ (I ^ n • (⊤ : Submodule R M)) := by
    refine ⟨x-y,he,?_⟩
    rw [map_sub,show N.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero N).mpr hy,sub_zero]
  rw [Submodule.map_smul''] at t
  exact Submodule.smul_mono le_rfl le_top t

end ANNS.ChapterIV.SteinLimit
