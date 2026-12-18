module

public import Oka.FibreTensorCover

/-! Transfer through a finite presentation on degree q cohomology. -/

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

def transfer : E ⊗[R] D.coh.A →+ L.H q := (Sheaf.H.map a q).comp e.toAddMonoidHom

include he i in
theorem transfer_tmul (y : E) (z : D.coh.A) :
    transfer a e (y ⊗ₜ[R] z) = Sheaf.H.map (v (l y)) q (D.coh.e z) := by
  change Sheaf.H.map a q (e _) = _
  rw [he,← i,Sheaf.H.map_comp_apply]

include he i j in
theorem transfer_onto (h : Generated q v) : Function.Surjective (transfer a e) := by
  apply h.onto
  intro y z
  obtain ⟨y,rfl⟩ := j y
  obtain ⟨z,rfl⟩ := D.coh.e.surjective z
  exact ⟨_,transfer_tmul l a i e he y z⟩

include he i in
theorem transfer_zero (s : Stalks D v) (w : l.ker ⊗[R] D.coh.A) :
    transfer a e (l.ker.subtype.rTensor D.coh.A w) = 0 := by
  induction w using TensorProduct.inductionOn with
  | tmul y z =>
    rw [LinearMap.rTensor_tmul,transfer_tmul l a i e he,show l (l.ker.subtype y) = 0 from y.property,
      s.zero]
    have := coh_additive Z q
    exact apply_zero (cohomology Z q) _
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
end Oka.Grauert.FibreTensor
