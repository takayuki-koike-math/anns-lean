module

public import Oka.DepthReverse

/-! Scalar sections of a surjection and scalar retractions of its kernel inclusion. -/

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

variable {s : R}

theorem factor_surjection (v : Function.Surjective g)
    {w : N →ₗ[R] V} (u : g.ker ≤ w.ker) : ∃ t : L →ₗ[R] V, t.comp g = w := by
  let e := LinearMap.liftOfSurjective (M₃ := V) v
  exact ⟨e ⟨w,u⟩,congrArg Subtype.val (e.symm_apply_apply ⟨w,u⟩)⟩

theorem factor_injection (u : Function.Injective f)
    {w : V →ₗ[R] N} (t : w.range ≤ f.range) : ∃ j : V →ₗ[R] M, f.comp j = w := by
  let e := LinearEquiv.ofInjective f u
  let d := w.codRestrict f.range (fun v => t (LinearMap.mem_range_self _ v))
  refine ⟨e.symm.toLinearMap.comp d,?_⟩
  ext v
  exact congrArg Subtype.val (e.apply_symm_apply (d v))

theorem scalar_section (a : Function.Exact f g) (v : Function.Surjective g)
    (t : s ∈ splitIdeal f) :
    ∃ j : L →ₗ[R] N, g.comp j = s • LinearMap.id := by
  obtain ⟨h,b⟩ := split_mem.mp t
  let w := s • (LinearMap.id : N →ₗ[R] N) - f.comp h
  have r (m : M) : h (f m) = s • m := LinearMap.congr_fun b m
  have l : g.ker ≤ w.ker := by
    rw [a.linearMap_ker_eq]
    rintro _ ⟨m,rfl⟩
    simp [w,r]
  obtain ⟨j,e⟩ := factor_surjection v l
  refine ⟨j,?_⟩
  ext z
  obtain ⟨y,rfl⟩ := v z
  have i : j (g y) = w y := LinearMap.congr_fun e y
  simp [i,w,a.apply_apply_eq_zero]

theorem scalar_retraction (u : Function.Injective f) (a : Function.Exact f g)
    {j : L →ₗ[R] N} (b : g.comp j = s • LinearMap.id) : s ∈ splitIdeal f := by
  let w := s • (LinearMap.id : N →ₗ[R] N) - j.comp g
  have r (l : L) : g (j l) = s • l := LinearMap.congr_fun b l
  have t : w.range ≤ f.range := by
    rw [← a.linearMap_ker_eq]
    rintro _ ⟨y,rfl⟩
    simp [w,r]
  obtain ⟨h,e⟩ := factor_injection u t
  apply split_mem.mpr
  refine ⟨h,?_⟩
  ext m
  apply u
  have i : f (h (f m)) = w (f m) := LinearMap.congr_fun e _
  simp [i,w,a.apply_apply_eq_zero]
end Oka.Grauert.Depth
