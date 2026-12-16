module

public import Oka.AdicMathlibTower

/-! Semilinear transport of adic completions and their canonical maps. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Tower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R S V W : Type} [CommRing R] [CommRing S] [AddCommGroup V] [AddCommGroup W]
variable [Module ℂ V] [Module ℂ W] [Module R V] [Module S W]
variable (I : Ideal R) (J : Ideal S) (e : R ≃+* S) (t : V ≃ₗ[ℂ] W)
variable (hi : Ideal.map e I = J) (ht : ∀ (a : R) (v : V), t (a • v) = e a • t v)


include hi ht in
theorem mem_transport (n : ℕ) (x : V) :
    x ∈ powPiece I V n ↔ t x ∈ powPiece J W n := by
  have eq : Ideal.map e (I^n) = J^n := by rw [Ideal.map_pow,hi]
  constructor
  · intro h
    refine Submodule.smul_induction_on h (p := fun v => t v ∈ powPiece J W n) ?_ ?_
    · intro a ha v _
      rw [ht]
      apply Submodule.smul_mem_smul _ Submodule.mem_top
      rw [← eq]
      exact Ideal.mem_map_of_mem e ha
    · intro v w hv hw
      rw [map_add]
      exact Submodule.add_mem _ hv hw
  · intro h
    rw [← t.symm_apply_apply x]
    refine Submodule.smul_induction_on h (p := fun w => t.symm w ∈ powPiece I V n) ?_ ?_
    · intro b hb w _
      rw [← eq,Ideal.mem_map_iff_of_surjective e e.surjective] at hb
      obtain ⟨a,ha,rfl⟩ := hb
      obtain ⟨v,rfl⟩ := t.surjective w
      rw [← ht,t.symm_apply_apply]
      exact Submodule.smul_mem_smul ha Submodule.mem_top
    · intro v w hv hw
      rw [map_add]
      exact Submodule.add_mem _ hv hw

variable [SMul ℂ R] [SMul ℂ S] [IsScalarTower ℂ R V] [IsScalarTower ℂ S W]

include hi ht in
theorem map_transport (n : ℕ) :
    ((powPiece I V n).restrictScalars ℂ).map t.toLinearMap =
      (powPiece J W n).restrictScalars ℂ := by
  ext w
  obtain ⟨v,rfl⟩ := t.surjective w
  constructor
  · rintro ⟨x,hx,h⟩
    have hv := t.injective (show t x = t v from h)
    exact (mem_transport I J e t hi ht n v).mp (hv ▸ hx)
  · intro h
    exact ⟨v,(mem_transport I J e t hi ht n v).mpr h,rfl⟩

def pieceTransport (n : ℕ) :
    (V ⧸ powPiece I V n) ≃ₗ[ℂ] (W ⧸ powPiece J W n) :=
  Submodule.Quotient.equiv ((powPiece I V n).restrictScalars ℂ)
    ((powPiece J W n).restrictScalars ℂ) t (map_transport I J e t hi ht n)

theorem pieceTransport_mk (n : ℕ) (x : V) :
    pieceTransport I J e t hi ht n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (t x) := rfl

def transport : AdicCompletion I V ≃ₗ[ℂ] AdicCompletion J W :=
  (mathlibEquiv I V).trans ((liftEquiv (t := (adicDiagram I V).arrows)
    (s := (adicDiagram J W).arrows) (pieceTransport I J e t hi ht) (by
      intro k n x
      obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rfl)).trans (mathlibEquiv J W).symm)

theorem transport_apply (x : AdicCompletion I V) (n : ℕ) :
    (transport I J e t hi ht x).val n = pieceTransport I J e t hi ht n (x.val n) := rfl

theorem transport_of (x : V) :
    transport I J e t hi ht (AdicCompletion.of I V x) = AdicCompletion.of J W (t x) :=
  AdicCompletion.ext (fun _ => rfl)

end Oka.Grauert.Tower
