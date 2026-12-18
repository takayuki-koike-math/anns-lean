module

public import Oka.FibreTensorRelations

/-! A comparison on a presentation descends when the target and the relations have generated cohomology. -/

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

include he i j in
theorem descend [Epi a] (s : Stalks D v) (g : Generated q v)
    {w : l.ker → (F ⟶ kernel a)}
    (hw : ∀ y, w y ≫ kernel.ι a = u (l.ker.subtype y))
    (h : Generated q w) : Realizes D.coh v := by
  let p := (l.rTensor D.coh.A).toAddMonoidHom
  have k (z) : p z = 0 ↔ transfer a e z = 0 := by
    refine ⟨fun hz => ?_,inverse_kernel l a e he hw h z⟩
    obtain ⟨y,rfl⟩ := (rTensor_exact D.coh.A (LinearMap.exact_subtype_ker_map l) j z).mp hz
    exact transfer_zero l a i e he s y
  obtain ⟨b,hb⟩ := FiniteLayer.quotient p (transfer a e)
    (LinearMap.rTensor_surjective D.coh.A j) (transfer_onto l a i j e he g) k
  refine ⟨b,fun y z => ?_⟩
  obtain ⟨y,rfl⟩ := j y
  have eq := hb (y ⊗ₜ[R] z)
  change b (l.rTensor D.coh.A (y ⊗ₜ[R] z)) = _ at eq
  rw [LinearMap.rTensor_tmul] at eq
  exact eq.trans (transfer_tmul l a i e he y z)
end Oka.Grauert.FibreTensor
