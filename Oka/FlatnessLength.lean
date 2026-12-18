module

public import Oka.RegularFree
public import Oka.FormalComparisonRees
public import Mathlib.RingTheory.Flat.Tensor
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.LocalRing.Length

/-! Finite modules annihilated by a power of the maximal ideal have finite length, with no hypothesis on the residue field. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Flatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing RingTheory.Sequence
variable {R : Type} [CommRing R] {M N F K : Type}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommGroup F] [Module R F] [AddCommGroup K] [Module R K]

open scoped TensorProduct


variable [IsLocalRing R]

theorem residue_artinian (R : Type) [CommRing R] [IsLocalRing R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsArtinian R (M ⧸ maximalIdeal R • (⊤ : Submodule R M)) := by
  let _ := Ideal.Quotient.field (maximalIdeal R)
  let L := M ⧸ maximalIdeal R • (⊤ : Submodule R M)
  have := Module.Finite.of_restrictScalars_finite R (R ⧸ maximalIdeal R) L
  exact isArtinian_of_surjective_algebraMap (R := R ⧸ maximalIdeal R) (M := L)
    (show Function.Surjective (algebraMap R (R ⧸ maximalIdeal R)) from Ideal.Quotient.mk_surjective)

theorem artinian [IsNoetherianRing R] [Module.Finite R M] (n : ℕ)
    (h : maximalIdeal R ^ n • (⊤ : Submodule R M) = ⊥) : IsArtinian R M := by
  induction n generalizing M with
  | zero =>
    rw [pow_zero,one_smul] at h
    have hs : Subsingleton M := ⟨fun x y => sub_eq_zero.mp
      (Submodule.mem_bot (R := R) |>.mp (show x-y ∈ (⊥ : Submodule R M) from
        h ▸ Submodule.mem_top))⟩
    infer_instance
  | succ n ih =>
    let L := maximalIdeal R • (⊤ : Submodule R M)
    refine (isArtinian_iff_submodule_quotient L).mpr ⟨ih ?_,residue_artinian R M⟩
    apply Submodule.map_injective_of_injective L.subtype_injective
    rw [Submodule.map_bot,Submodule.map_smul'',Submodule.map_top,Submodule.range_subtype]
    change maximalIdeal R ^ n • (maximalIdeal R • (⊤ : Submodule R M)) = ⊥
    rw [← mul_smul,← pow_succ]
    exact h

theorem quotient_length [IsNoetherianRing R] (J : Ideal R) {n : ℕ}
    (h : maximalIdeal R ^ n ≤ J) : IsFiniteLength R (R ⧸ J) := by
  refine isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance,artinian n ?_⟩
  refine eq_bot_iff.mpr (Submodule.smul_le.mpr ?_)
  intro a ha x _
  rw [Submodule.mem_bot]
  obtain ⟨y,rfl⟩ := J.mkQ_surjective x
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero J).mpr (J.mul_mem_right y (h ha))
end Oka.Grauert.Flatness
