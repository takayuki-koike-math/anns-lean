module

public import Oka.DepthBlock

/-! An approximate inverse modulo a prime gives a scalar splitting over the original ring. -/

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

theorem block_split {s t : R} {e : V →ₗ[R] M} {j : M →ₗ[R] V}
    (a : e.comp j = s • LinearMap.id) (b : t ∈ splitIdeal (block f e j s)) :
    t*s ∈ splitIdeal f := by
  obtain ⟨h,u⟩ := split_mem.mp b
  refine split_mem.mpr ⟨s • e.comp (h.comp (LinearMap.inl R N V)),?_⟩
  ext w
  have d : h (block f e j s (j w)) = t • j w := LinearMap.congr_fun u _
  have z : e (j w) = s • w := LinearMap.congr_fun a _
  change s • e (h (LinearMap.inl R N V (f w))) = (t*s) • w
  rw [← map_smul,← map_smul,← block_apply a,d,map_smul,z,mul_smul]

theorem avoids_prime [Nontrivial R] [Module.Finite R M] [Module.Finite R N]
    [Module.Free R N] [p.IsPrime] {s : R} (y : s ∈ projectiveIdeal R M) (a : s ∉ p)
    (t : ∀ v : M, f v ∈ p • (⊤ : Submodule R N) → s • v ∈ p • (⊤ : Submodule R M)) :
    ¬splitIdeal f ≤ p := by
  obtain ⟨m,e,v⟩ := free_cover R M
  obtain ⟨j,b⟩ := projective_section v y
  let _ : Module.Finite R (N × (Fin m → R)) :=
    Module.Finite.of_basis ((Module.finBasis R N).prod (Pi.basisFun R (Fin m)))
  have l : Reflects (block f e j s) p := block_reflects a t
  obtain ⟨r,h,z,eq⟩ := scalar_inverse (p := p) (f := block f e j s) (reflects_iff.mp l)
  intro i
  have k := i (block_split (f := f) b ((split_mem (s := r) (f := block f e j s)).mpr ⟨z,eq⟩))
  exact (Ideal.IsPrime.mem_or_mem inferInstance k).elim h a
end Oka.Grauert.Depth
