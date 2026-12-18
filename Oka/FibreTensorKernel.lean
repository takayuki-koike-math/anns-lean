module

public import Oka.FibreTensorCokernel

/-! A surjection of finite coefficient modules gives the expected kernel family when stalks are flat. -/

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

theorem kernel_stalks (t : Stalks D u) (s : Stalks D v) (h : Flat D)
    (l : E →ₗ[R] E') (a : G ⟶ L) (i : ∀ y, u y ≫ a = v (l y))
    (j : Function.Surjective l) :
    ∃ w : l.ker → (F ⟶ kernel a),
      Stalks D w ∧ ∀ y, w y ≫ kernel.ι a = u (l.ker.subtype y) := by
  have k (y : l.ker) : u (l.ker.subtype y) ≫ a = 0 := by
    rw [i,show l (l.ker.subtype y) = 0 from y.property,s.zero]
  let w := fun y => kernel.lift a (u (l.ker.subtype y)) (k y)
  have e (y : l.ker) : w y ≫ kernel.ι a = u (l.ker.subtype y) :=
    kernel.lift_ι _ _ _
  refine ⟨w,?_,e⟩
  intro x
  let B := D.stalk x
  have := h x
  obtain ⟨c,hc⟩ := t x
  obtain ⟨d,hd⟩ := s x
  obtain ⟨g,hg⟩ := FiniteLayer.left
    (l.ker.subtype.rTensor B.A).toAddMonoidHom (l.rTensor B.A)
    (AbPoint.map x (kernel.ι a)) (AbPoint.map x a)
    (rTensor_exact B.A (LinearMap.exact_subtype_ker_map l) j) (kernel_exact x a)
    (Module.Flat.rTensor_preserves_injective_linearMap (M := B.A)
      l.ker.subtype l.ker.subtype_injective) (kernel_injective x a)
    c d (through B l a i c d hc hd)
  refine ⟨g,fun y z => ?_⟩
  apply kernel_injective x a
  rw [hg]
  change c (l.ker.subtype.rTensor B.A (y ⊗ₜ[R] z)) =
    AbPoint.map x (kernel.ι a) (AbPoint.map x (w y) (B.e z))
  rw [LinearMap.rTensor_tmul,hc,← AbPoint.comp,e]
  rfl
end Oka.Grauert.FibreTensor
