module

public import Oka.FibreTensorTransfer

/-! The image of the cohomology of the relations sheaf dies under the tensor projection. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan AbPoint
variable {Z : Type} [TopologicalSpace Z] {F G L : AbSheaf Z}
variable {R : Type} [CommRing R] {E E' : Type}
variable [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']
variable {q : ℕ} {P : AbSheaf Z ⥤ AddCommGrpCat.{0}}
open scoped TensorProduct
variable {D : Action R F q} {u : E → (F ⟶ G)} {v : E' → (F ⟶ L)}
variable (l : E →ₗ[R] E') (a : G ⟶ L)
variable (i : ∀ y, u y ≫ a = v (l y)) (j : Function.Surjective l)
variable (e : (E ⊗[R] D.coh.A) ≃+ G.H q)
variable (he : ∀ y z, e (y ⊗ₜ[R] z) = Sheaf.H.map (u y) q (D.coh.e z))

variable {w : l.ker → (F ⟶ kernel a)}
variable (hw : ∀ y, w y ≫ kernel.ι a = u (l.ker.subtype y))
variable (h : Generated q w)

def inverse : (kernel a).H q →+ E' ⊗[R] D.coh.A :=
  (l.rTensor D.coh.A).toAddMonoidHom.comp
    (e.symm.toAddMonoidHom.comp (Sheaf.H.map (kernel.ι a) q))

include he hw h in
theorem inverse_zero (x : (kernel a).H q) : inverse l a e x = 0 := by
  apply h.vanish
  intro y z
  obtain ⟨z,rfl⟩ := D.coh.e.surjective z
  change l.rTensor D.coh.A (e.symm (Sheaf.H.map (kernel.ι a) q (Sheaf.H.map (w y) q _))) = 0
  rw [← Sheaf.H.map_comp_apply,hw,← he,e.symm_apply_apply,LinearMap.rTensor_tmul,
    show l (l.ker.subtype y) = 0 from y.property,TensorProduct.zero_tmul]

include he hw h in
theorem inverse_kernel [Epi a] (z : E ⊗[R] D.coh.A) (hz : transfer a e z = 0) :
    l.rTensor D.coh.A z = 0 := by
  obtain ⟨x,hx⟩ := kernel_lift a q (e z) hz
  have t := inverse_zero l a e he hw h x
  change l.rTensor D.coh.A (e.symm (Sheaf.H.map (kernel.ι a) q x)) = 0 at t
  rwa [hx,e.symm_apply_apply] at t
end Oka.Grauert.FibreTensor
