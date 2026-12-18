module

public import Oka.FibreTensorCyclic

/-! Finite direct sums of a tensor family computed using tensor products of finite products. -/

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

variable (n : ℕ)

def columns (u : E → (F ⟶ G)) (y : Fin n → E) : F ⟶ copies G n :=
  column fun i => u (y i)

omit [AddCommGroup E] in
theorem columns_get (u : E → (F ⟶ G)) (y : Fin n → E) (i : Fin n) :
    columns n u y ≫ get G i = u (y i) :=
  column_get _ _

def distribute (R E A : Type) [CommRing R] [AddCommGroup E] [Module R E]
    [AddCommGroup A] [Module R A] :
    ((Fin n → E) ⊗[R] A) ≃ₗ[R] (Fin n → E ⊗[R] A) :=
  (TensorProduct.comm R _ _).trans
    ((TensorProduct.piRight R R A (fun _ : Fin n => E)).trans
      (LinearEquiv.piCongrRight (fun _ => TensorProduct.comm R A E)))

theorem distribute_tmul {A : Type} [AddCommGroup A] [Module R A]
    (y : Fin n → E) (z : A) (i : Fin n) :
    distribute n R E A (y ⊗ₜ[R] z) i = (y i) ⊗ₜ[R] z := rfl

theorem columns_realize [P.Additive] (B : Model R P F) {u : E → (F ⟶ G)}
    (h : Realizes B u) : Realizes B (columns n u) := by
  obtain ⟨e,he⟩ := h
  let v := unpackEquiv P G n
  let w := (distribute n R E B.A).toAddEquiv.trans (AddEquiv.piCongrRight fun _ : Fin n => e)
  refine ⟨w.trans v.symm,fun y z => ?_⟩
  apply v.injective
  rw [AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
  funext i
  change e (distribute n R E B.A (y ⊗ₜ[R] z) i) =
    AbPoint.apply P (get G i) (AbPoint.apply P (columns n u y) (B.e z))
  rw [distribute_tmul,he,← apply_comp,columns_get]

theorem columns_stalks {D : Action R F q} {u : E → (F ⟶ G)} (h : Stalks D u) :
    Stalks D (columns n u) := by
  intro x
  have := additivity x
  exact columns_realize n (D.stalk x) (h x)

theorem columns_coh {D : Action R F q} {u : E → (F ⟶ G)} (h : Realizes D.coh u) :
    Realizes D.coh (columns n u) := by
  have := coh_additive Z q
  exact columns_realize n D.coh h
end Oka.Grauert.FibreTensor
