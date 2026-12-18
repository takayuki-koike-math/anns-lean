module

public import Oka.DepthCodimension

/-! The projectivity ideal from any right exact presentation with projective middle term. -/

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

theorem factor_projective [Module.Projective R V] {w : V →ₗ[R] N} (t : w.range ≤ f.range) :
    ∃ j : V →ₗ[R] M, f.comp j = w := by
  let u := w.codRestrict f.range (fun x => t (LinearMap.mem_range_self _ x))
  obtain ⟨j,h⟩ := Module.projective_lifting_property f.rangeRestrict u f.surjective_rangeRestrict
  refine ⟨j,?_⟩
  ext x
  exact congrArg Subtype.val (LinearMap.congr_fun h x)

theorem presentation [Module.Projective R N] (a : Function.Exact f g)
    (v : Function.Surjective g) (s : R) :
    s ∈ projectiveIdeal R L ↔ ∃ h : N →ₗ[R] M, (f.comp h).comp f = s • f := by
  constructor
  · intro l
    obtain ⟨j,e⟩ := projective_section v l
    let w := s • (LinearMap.id : N →ₗ[R] N) - j.comp g
    have r : w.range ≤ f.range := by
      rw [← a.linearMap_ker_eq]
      rintro _ ⟨y,rfl⟩
      have i : g (j (g y)) = s • g y := LinearMap.congr_fun e _
      simp [w,i]
    obtain ⟨h,t⟩ := factor_projective r
    refine ⟨h,?_⟩
    rw [t]
    ext x
    simp [w,a.apply_apply_eq_zero]
  · rintro ⟨h,t⟩
    let w := s • (LinearMap.id : N →ₗ[R] N) - f.comp h
    have r : g.ker ≤ w.ker := by
      rw [a.linearMap_ker_eq]
      rintro _ ⟨x,rfl⟩
      have e : f (h (f x)) = s • f x := LinearMap.congr_fun t _
      simp [w,e]
    obtain ⟨j,b⟩ := factor_surjection v r
    apply projective_factor (g := g) (j := j)
    ext y
    obtain ⟨z,rfl⟩ := v y
    have i : j (g z) = w z := LinearMap.congr_fun b _
    simp [i,w,a.apply_apply_eq_zero]
end Oka.Grauert.Depth
