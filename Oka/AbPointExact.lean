module

public import Oka.AbPointBasic

/-! Exact sequences of sheaves and of their stalks, including kernels and cokernels. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AbPoint
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Cartan ClosedSupport
variable {Z : Type} [TopologicalSpace Z] {F G L D : AbSheaf Z}
variable (x : Z) (a : F ⟶ G) (b : G ⟶ L)

theorem exact_iff (e : a ≫ b = 0) :
    (ShortComplex.mk a b e).Exact ↔ ∀ y : Z, Function.Exact (map y a) (map y b) := by
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  refine forall_congr' fun y => ?_
  rw [ShortComplex.ab_exact_iff]
  refine ⟨fun t z => ⟨t z,?_⟩,fun t z h => (t z).mp h⟩
  rintro ⟨w,rfl⟩
  rw [← comp,e,zero]

theorem kernel_exact : Function.Exact (map x (kernel.ι a)) (map x a) :=
  (exact_iff _ _ (kernel.condition a)).mp (ShortComplex.exact_kernel a) x

theorem cokernel_exact : Function.Exact (map x a) (map x (cokernel.π a)) :=
  (exact_iff _ _ (cokernel.condition a)).mp (ShortComplex.exact_cokernel a) x

theorem kernel_injective : Function.Injective (map x (kernel.ι a)) :=
  (mono_iff _).mp inferInstance x

theorem cokernel_surjective : Function.Surjective (map x (cokernel.π a)) :=
  (epi_iff _).mp inferInstance x

theorem mono_kernel [Epi a] :
    (ShortComplex.mk (kernel.ι a) a (kernel.condition a)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel a) inferInstance inferInstance

theorem epi_cokernel [Mono a] :
    (ShortComplex.mk a (cokernel.π a) (cokernel.condition a)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel a) inferInstance inferInstance

theorem kernel_lift [Epi a] (q : ℕ) (z : F.H q) (e : Sheaf.H.map a q z = 0) :
    ∃ w, Sheaf.H.map (kernel.ι a) q w = z :=
  Sheaf.H.longSequence_exact₂ (mono_kernel a) z e

theorem cokernel_lift [Mono a] (q : ℕ) (z : G.H q) (e : Sheaf.H.map (cokernel.π a) q z = 0) :
    ∃ w, Sheaf.H.map a q w = z :=
  Sheaf.H.longSequence_exact₂ (epi_cokernel a) z e
end Oka.Grauert.AbPoint
