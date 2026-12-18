module

public import Oka.DepthSection

/-! The projectivity ideal is intrinsic and computable from any presentation with a projective middle term. -/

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

def projectiveIdeal (R L : Type) [CommRing R] [AddCommGroup L] [Module R L] : Ideal R where
  carrier := {s | ∀ (V : Type) [AddCommGroup V] [Module R V] (u : V →ₗ[R] L),
    Function.Surjective u → ∃ j : L →ₗ[R] V, u.comp j = s • LinearMap.id}
  zero_mem' := by
    intro V _ _ u _
    exact ⟨0,by simp⟩
  add_mem' := by
    intro s t a b V _ _ u v
    obtain ⟨j,h⟩ := a V u v
    obtain ⟨k,l⟩ := b V u v
    exact ⟨j + k,by rw [LinearMap.comp_add,h,l,add_smul]⟩
  smul_mem' := by
    intro s t a V _ _ u v
    obtain ⟨j,h⟩ := a V u v
    exact ⟨s • j,by rw [LinearMap.comp_smul,h,smul_smul,smul_eq_mul]⟩

theorem projective_section (v : Function.Surjective g) {s : R} (h : s ∈ projectiveIdeal R L) :
    ∃ j : L →ₗ[R] N, g.comp j = s • LinearMap.id := h N g v

theorem projective_factor [Module.Projective R N] {s : R} {j : L →ₗ[R] N}
    (h : g.comp j = s • LinearMap.id) : s ∈ projectiveIdeal R L := by
  intro V _ _ u v
  obtain ⟨a,b⟩ := Module.projective_lifting_property u g v
  exact ⟨a.comp j,by rw [← LinearMap.comp_assoc,b,h]⟩

theorem projective_eq [Module.Projective R N]
    (u : Function.Injective f) (a : Function.Exact f g) (v : Function.Surjective g) :
    projectiveIdeal R L = splitIdeal f := by
  ext s
  constructor
  · intro h
    obtain ⟨_,b⟩ := projective_section v h
    exact scalar_retraction u a b
  · intro h
    obtain ⟨_,b⟩ := scalar_section a v h
    exact projective_factor b

theorem projective_top [Module.Projective R M] : projectiveIdeal R M = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  exact projective_factor (g := LinearMap.id) (j := LinearMap.id) (by simp)
end Oka.Grauert.Depth
