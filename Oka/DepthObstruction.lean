module

public import Oka.DepthExtension

/-! The ideal of scalars for which a linear map has a left inverse up to that scalar. -/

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

def splitIdeal (f : M →ₗ[R] N) : Ideal R where
  carrier := {s | ∃ h : N →ₗ[R] M, h.comp f = s • LinearMap.id}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro s t ⟨h,p⟩ ⟨j,q⟩
    exact ⟨h + j,by rw [LinearMap.add_comp,p,q,add_smul]⟩
  smul_mem' := by
    rintro s t ⟨h,p⟩
    exact ⟨s • h,by rw [LinearMap.smul_comp,p,smul_smul,smul_eq_mul]⟩

theorem split_mem {s : R} : s ∈ splitIdeal f ↔
    ∃ h : N →ₗ[R] M, h.comp f = s • LinearMap.id := Iff.rfl

theorem in_ideal (f : M →ₗ[R] N) {v : M} (u : v ∈ I • (⊤ : Submodule R M)) :
    f v ∈ I • (⊤ : Submodule R N) := by
  have h := Submodule.mem_map_of_mem (f := f) u
  rw [Submodule.map_smul''] at h
  exact Submodule.smul_mono (le_refl I) le_top h

theorem lift_ideal (v : Function.Surjective g) {y : L} (u : y ∈ I • (⊤ : Submodule R L)) :
    ∃ z ∈ I • (⊤ : Submodule R N), g z = y := by
  rw [← Submodule.mem_map,Submodule.map_smul'',Submodule.map_top,
    LinearMap.range_eq_top.mpr v]
  exact u

def Reflects (f : M →ₗ[R] N) (I : Ideal R) : Prop :=
  ∀ w : M, f w ∈ I • (⊤ : Submodule R N) → w ∈ I • (⊤ : Submodule R M)

theorem reflects_of_regular {s : R} (a : s ∈ splitIdeal f)
    (t : IsSMulRegular (M ⧸ (I • ⊤ : Submodule R M)) s) : Reflects f I := by
  obtain ⟨h,b⟩ := split_mem.mp a
  intro w hw
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp t
  change (s • (LinearMap.id : M →ₗ[R] M)) w ∈ _
  rw [← b]
  exact in_ideal h hw
end Oka.Grauert.Depth
