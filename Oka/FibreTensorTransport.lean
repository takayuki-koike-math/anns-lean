module

public import Oka.FibreTensorModel

/-! A pure-tensor test for arbitrary additive comparisons and transport along a linear map. -/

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

variable (B : Model R P F) {u : E → (F ⟶ G)} {w : E' → (F ⟶ L)}

theorem pure_ext {K : Type} [AddCommGroup K] {a b : E ⊗[R] B.A →+ K}
    (h : ∀ y z, a (y ⊗ₜ[R] z) = b (y ⊗ₜ[R] z)) : a = b := by
  apply AddMonoidHom.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul y z => exact h y z
  | add s t hs ht => rw [map_add,map_add,hs,ht]

theorem recognize (t : Realizes B u) (a : E ⊗[R] B.A →+ P.obj G)
    (h : ∀ y z, a (y ⊗ₜ[R] z) = AbPoint.apply P (u y) (B.e z)) :
    Function.Bijective a := by
  obtain ⟨e,he⟩ := t
  have eq : a = e.toAddMonoidHom := pure_ext B (fun y z => (h y z).trans (he y z).symm)
  rw [eq]
  exact e.bijective

theorem through (l : E →ₗ[R] E') (a : G ⟶ L)
    (i : ∀ y, u y ≫ a = w (l y))
    (v : (E ⊗[R] B.A) ≃+ P.obj G) (s : (E' ⊗[R] B.A) ≃+ P.obj L)
    (hv : ∀ y z, v (y ⊗ₜ[R] z) = AbPoint.apply P (u y) (B.e z))
    (hs : ∀ y z, s (y ⊗ₜ[R] z) = AbPoint.apply P (w y) (B.e z))
    (t : E ⊗[R] B.A) : s (l.rTensor B.A t) = AbPoint.apply P a (v t) := by
  induction t using TensorProduct.inductionOn with
  | tmul y z => rw [LinearMap.rTensor_tmul,hv,hs,← i,apply_comp]
  | add m n hm hn => rw [map_add,map_add,map_add,map_add,hm,hn]

theorem onto (t : Realizes B u) (s : Realizes B w) (l : E →ₗ[R] E')
    (a : G ⟶ L) (i : ∀ y, u y ≫ a = w (l y)) (j : Function.Surjective l) :
    Function.Surjective (AbPoint.apply P a) := by
  obtain ⟨v,hv⟩ := t
  obtain ⟨z,hz⟩ := s
  intro y
  obtain ⟨y,rfl⟩ := z.surjective y
  obtain ⟨y,rfl⟩ := LinearMap.rTensor_surjective B.A j y
  exact ⟨_,(through B l a i v z hv hz y).symm⟩
end Oka.Grauert.FibreTensor
