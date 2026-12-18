module

public import Oka.FlatnessEquations

/-! The parameter criterion without any quotient modules. Each cancellation is taken modulo the preceding parameters. -/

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


variable (M) (l : List R)

def Cancels : Prop :=
  ∀ i : Fin l.length, ∀ v : M,
    l[i] • v ∈ Ideal.ofList (l.take i.val) • (⊤ : Submodule R M) →
    v ∈ Ideal.ofList (l.take i.val) • (⊤ : Submodule R M)

theorem regular_quotient (I : Submodule R M) (r : R) :
    IsSMulRegular (M ⧸ I) r ↔ ∀ v : M, r • v ∈ I → v ∈ I := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  constructor
  · intro h v hv
    apply (Submodule.Quotient.mk_eq_zero I).mp
    apply h
    rw [← Submodule.Quotient.mk_smul]
    exact (Submodule.Quotient.mk_eq_zero I).mpr hv
  · intro h v
    obtain ⟨w,rfl⟩ := I.mkQ_surjective v
    change r • Submodule.Quotient.mk w = (0 : M ⧸ I) → Submodule.Quotient.mk w = (0 : M ⧸ I)
    rw [← Submodule.Quotient.mk_smul,Submodule.Quotient.mk_eq_zero,Submodule.Quotient.mk_eq_zero]
    exact h w

theorem cancels_iff : Cancels M l ↔ IsWeaklyRegular M l := by
  rw [isWeaklyRegular_iff_Fin]
  exact forall_congr' fun i => (regular_quotient M _ _).symm

theorem singleton (r : R) : Cancels M [r] ↔ Function.Injective (fun v : M => r • v) :=
  (cancels_iff M [r]).trans (isWeaklyRegular_singleton_iff M r)
end Oka.Grauert.Flatness
