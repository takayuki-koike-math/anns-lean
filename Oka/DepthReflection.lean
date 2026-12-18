module

public import Oka.DepthObstruction

/-! Descending a regular element to the cokernel by testing injectivity modulo an enlarged ideal. -/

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

open scoped Pointwise

theorem reflects_bot : Reflects f ⊥ ↔ Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  simp only [Reflects,Submodule.bot_smul,Submodule.mem_bot]

theorem descend (a : Function.Exact f g) (v : Function.Surjective g)
    (h : Reflects f (I ⊔ Ideal.span {x}))
    (t : IsSMulRegular (N ⧸ (I • ⊤ : Submodule R N)) x) :
    IsSMulRegular (L ⧸ (I • ⊤ : Submodule R L)) x := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at t ⊢
  intro y hy
  obtain ⟨z,rfl⟩ := v y
  obtain ⟨b,hb,e⟩ := lift_ideal v hy
  obtain ⟨w,hw⟩ := (a (x • z - b)).mp (by rw [map_sub,map_smul,e,sub_self])
  have l : f w ∈ (I ⊔ Ideal.span {x}) • (⊤ : Submodule R N) := by
    rw [hw,Submodule.sup_smul,Submodule.ideal_span_singleton_smul]
    exact Submodule.sub_mem _
      (Submodule.mem_sup_right ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨z,Submodule.mem_top,rfl⟩)) (Submodule.mem_sup_left hb)
  have j := h w l
  rw [Submodule.sup_smul,Submodule.ideal_span_singleton_smul] at j
  obtain ⟨c,hc,r,hr,rfl⟩ := Submodule.mem_sup.mp j
  obtain ⟨d,_,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hr
  rw [map_add,map_smul] at hw
  have u : f c + b = x • (z - f d) := by
    rw [smul_sub,eq_sub_iff_add_eq]
    rw [add_right_comm,hw,sub_add_cancel]
  have m := in_ideal g (t (z - f d) (u ▸ Submodule.add_mem _ (in_ideal f hc) hb))
  rwa [map_sub,a.apply_apply_eq_zero,sub_zero] at m
end Oka.Grauert.Depth
