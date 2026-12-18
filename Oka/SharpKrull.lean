module

public import Oka.StalkModuleKrull

/-! Local ideals are closed. Nonmembership of any power of an element can already be detected on one finite jet. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (m : Ideal R)

theorem intersection (h : m ≠ ⊤) (I : Ideal R) : (⨅ k : ℕ, I ⊔ m ^ k) = I := by
  refine le_antisymm ?_ (le_iInf fun _ => le_sup_left)
  intro x hx
  apply (Submodule.Quotient.mk_eq_zero I).mp
  change I.mkQ x ∈ (⊥ : Submodule R (R ⧸ I))
  rw [← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing m h,Submodule.mem_iInf]
  intro k
  rw [Submodule.mem_iInf] at hx
  obtain ⟨a,ha,v,hv,rfl⟩ := Submodule.mem_sup.mp (hx k)
  rw [map_add,show I.mkQ a = 0 from (Submodule.Quotient.mk_eq_zero I).mpr ha,zero_add]
  have hv' := Submodule.smul_mem_smul hv
    (show I.mkQ 1 ∈ (⊤ : Submodule R (R ⧸ I)) from Submodule.mem_top)
  rw [← map_smul,smul_eq_mul,mul_one] at hv'
  exact hv'

theorem detect (h : m ≠ ⊤) (I : Ideal R) {x : R} {r : ℕ} (hx : x ^ r ∉ I) :
    ∃ k : ℕ, ∀ z : R, z - x ∈ m ^ k → z ^ r ∉ I := by
  by_contra! e
  apply hx
  rw [← intersection m h I,Submodule.mem_iInf]
  intro k
  obtain ⟨z,hz,hp⟩ := e k
  have eq := Ideal.Quotient.eq.mpr (show z - x ∈ I ⊔ m ^ k from (show m^k ≤ I ⊔ m^k from le_sup_right) hz)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_pow,← eq,← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((show I ≤ I ⊔ m^k from le_sup_left) hp)
end Oka.Grauert.Nullstellensatz
