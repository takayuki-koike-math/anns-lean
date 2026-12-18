module

public import Oka.DepthDivision

/-! An associated prime grows strictly after cutting by a regular element in a local ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Depth
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 198000
open RingTheory Sequence IsLocalRing
open scoped ENat
variable {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
variable {M N V L : Type} [AddCommGroup M] [Module R M] [Module.Finite R M]
variable [AddCommGroup N] [Module R N] [Module.Finite R N]
variable [AddCommGroup V] [Module R V] [Module.Finite R V]
variable [AddCommGroup L] [Module R L] [Module.Finite R L]
variable {p q I : Ideal R} {n k d : ℕ} {x : R} {l : List R}

open scoped Pointwise

theorem cut_prime (a : IsAssociatedPrime p M) (h : x ∈ maximalIdeal R)
    (t : IsSMulRegular M x) :
    ∃ q : Ideal R, IsAssociatedPrime q (QuotSMulTop x M) ∧ p < q := by
  obtain ⟨j,m,b⟩ := isAssociatedPrime_iff.mp a
  have e : m ≠ 0 := by
    intro hm
    apply j.ne_top
    rw [b]
    apply top_unique
    intro r _
    rw [Submodule.mem_colon_singleton,hm,smul_zero]
    exact Submodule.zero_mem _
  obtain ⟨k,v,l,w⟩ := primitive h e
  let u : QuotSMulTop x M := (x • (⊤ : Submodule R M)).mkQ v
  have z : u ≠ 0 := fun g => w ((Submodule.Quotient.mk_eq_zero _).mp g)
  obtain ⟨q,r,s⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R u z
  refine ⟨q,r,?_,?_⟩
  · intro y hy
    rw [b,Submodule.mem_colon_singleton,Submodule.mem_bot] at hy
    have g : y • v = 0 := by
      apply t.pow k
      change x ^ k • (y • v) = x ^ k • (0 : M)
      rw [smul_comm,l,hy,smul_zero]
    apply s
    rw [Submodule.mem_colon_singleton,Submodule.mem_bot]
    exact (map_smul _ _ _).symm.trans ((congrArg _ g).trans (map_zero _))
  intro i
  have a' : x ∈ q := by
    apply s
    rw [Submodule.mem_colon_singleton,Submodule.mem_bot]
    change x • (x • (⊤ : Submodule R M)).mkQ v = 0
    rw [← map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨v,Submodule.mem_top,rfl⟩
  have a'' := i a'
  rw [b,Submodule.mem_colon_singleton,Submodule.mem_bot] at a''
  exact e (t (a''.trans (smul_zero x).symm))
end Oka.Grauert.Depth
