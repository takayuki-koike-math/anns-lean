module

public import Oka.DepthCover

/-! Adjoining a complementary endomorphism to produce a map between free modules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Depth
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 198000
open RingTheory Sequence IsLocalRing
open scoped ENat
variable {R : Type} [CommRing R]
variable {M N V L : Type} [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N]
variable [AddCommGroup V] [Module R V]
variable [AddCommGroup L] [Module R L]
variable {p q I : Ideal R} {n k d : ℕ} {x : R} {l : List R}
variable {f : M →ₗ[R] N} {g : N →ₗ[R] L}

variable {s : R} {e : V →ₗ[R] M} {j : M →ₗ[R] V}

def block (f : M →ₗ[R] N) (e : V →ₗ[R] M) (j : M →ₗ[R] V) (s : R) :
    V →ₗ[R] N × V :=
  (f.comp e).prod (s • LinearMap.id - j.comp e)

theorem block_apply (a : e.comp j = s • LinearMap.id) (w : M) :
    block f e j s (j w) = s • LinearMap.inl R N V (f w) := by
  have t : e (j w) = s • w := LinearMap.congr_fun a w
  simp [block,t]

theorem cancel_scale [Nontrivial R] [Module.Finite R V] [Module.Free R V]
    [p.IsPrime] (a : s ∉ p) {w : V} (h : s • w ∈ p • (⊤ : Submodule R V)) :
    w ∈ p • (⊤ : Submodule R V) := by
  by_contra t
  obtain ⟨u,b⟩ := separate_form t
  have e := forms_mem u h
  rw [map_smul,smul_eq_mul] at e
  exact (Ideal.IsPrime.mem_or_mem inferInstance e).elim a b

theorem block_reflects [Nontrivial R] [Module.Finite R V] [Module.Free R V]
    [p.IsPrime] (a : s ∉ p)
    (t : ∀ v : M, f v ∈ p • (⊤ : Submodule R N) → s • v ∈ p • (⊤ : Submodule R M)) :
    Reflects (block f e j s) p := by
  intro w h
  have b : f (e w) ∈ p • (⊤ : Submodule R N) := in_ideal (LinearMap.fst R N V) h
  have c : s • w - j (e w) ∈ p • (⊤ : Submodule R V) := in_ideal (LinearMap.snd R N V) h
  have u := in_ideal j (t (e w) b)
  rw [map_smul] at u
  have v := Submodule.add_mem _ (Submodule.smul_mem _ s c) u
  rw [smul_sub,sub_add_cancel] at v
  exact cancel_scale a (cancel_scale a v)
end Oka.Grauert.Depth
