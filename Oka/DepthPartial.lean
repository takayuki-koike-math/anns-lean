module

public import Oka.DepthDual

/-! Constructing a left inverse up to a scalar, one basis vector at a time. -/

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

theorem partial_inverse {ι : Type} [Nontrivial R] [p.IsPrime] [Module.Finite R N]
    [Module.Free R N] (B : Module.Basis ι R M) (f : M →ₗ[R] N)
    (a : Function.Injective (f.lTensor (R ⧸ p))) (F : Finset ι) :
    ∃ d ∉ p, ∃ g : N →ₗ[R] M, (∀ i ∈ F, g (f (B i)) = d • B i) ∧
      ∀ i ∉ F, ∀ y, B.coord i (g y) = 0 := by
  induction F using Finset.induction_on with
  | empty => exact ⟨1,Ideal.IsPrime.one_notMem inferInstance,0,by simp,by simp⟩
  | @insert j F hj ih =>
    obtain ⟨d,u,g,b,z⟩ := ih
    let w := d • B j - g (f (B j))
    have e : B.coord j w = d := by
      unfold w
      rw [map_sub,map_smul,z j hj]
      simp [Module.Basis.coord_apply]
    have l : f w ∉ p • (⊤ : Submodule R N) := by
      intro t
      apply u
      rw [← e]
      exact forms_mem (B.coord j) (reflect_mod a t)
    obtain ⟨ψ,hy⟩ := separate_form l
    let h : N →ₗ[R] R := ψ.comp (d • LinearMap.id - f.comp g)
    have hh (v : M) : h (f v) = ψ (f (d • v - g (f v))) := by
      simp [h]
    refine ⟨ψ (f w) * d,fun m => (Ideal.IsPrime.mem_or_mem inferInstance m).elim hy u,
      ψ (f w) • g + h.smulRight w,?_,?_⟩
    · intro i hi
      rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,hh,mul_smul]
      rcases Finset.mem_insert.mp hi with rfl|hi
      · change ψ (f w) • g (f (B i)) + ψ (f w) • w = _
        rw [← smul_add]
        simp [w]
      · simp [b i hi]
    · intro i hi y
      obtain ⟨ne,ni⟩ := not_or.mp (mt Finset.mem_insert.mpr hi)
      have h0 : B.coord i w = 0 := by
        unfold w
        rw [map_sub,map_smul,z i ni]
        simp [Module.Basis.coord_apply,ne]
      rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,
        map_add,map_smul,map_smul,h0,z i ni]
      simp
end Oka.Grauert.Depth
