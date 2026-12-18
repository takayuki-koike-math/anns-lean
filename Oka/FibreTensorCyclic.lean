module

public import Oka.FibreTensorSurjective
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! A cyclic coefficient module realized by a quotient of the sheaf. -/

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

variable (I : Ideal R) (a : F ⟶ G)

def rep (y : R ⧸ I) : R := (Ideal.Quotient.mk_surjective y).choose

theorem rep_spec (y : R ⧸ I) : Ideal.Quotient.mk I (rep I y) = y :=
  (Ideal.Quotient.mk_surjective y).choose_spec

theorem rep_tmul (y : R ⧸ I) {A : Type} [AddCommGroup A] [Module R A] (z : A) :
    y ⊗ₜ[R] z = (1 : R ⧸ I) ⊗ₜ[R] (rep I y • z) := by
  rw [← TensorProduct.smul_tmul]
  have e : rep I y • (1 : R ⧸ I) = y := by
    change Ideal.Quotient.mk I (rep I y) * 1 = y
    rw [mul_one,rep_spec]
  rw [e]

def cyclic (D : Action R F q) (y : R ⧸ I) : F ⟶ G :=
  D.scalar (rep I y) ≫ a

theorem cyclic_realizes (B : Model R P F) (D : Action R F q)
    (s : ∀ r z, AbPoint.apply P (D.scalar r) (B.e z) = B.e (r • z))
    (t : QuotientAt B I a) : Realizes B (cyclic I a D) := by
  let f := (TensorProduct.mk R (R ⧸ I) B.A 1).toAddMonoidHom
  let g := (AbPoint.apply P a).comp B.e.toAddMonoidHom
  obtain ⟨e,he⟩ := FiniteLayer.quotient f g (FiniteLayer.unit_onto I)
    (t.1.comp B.e.surjective) (fun z => (FiniteLayer.unit_ker I z).trans (t.2 z).symm)
  refine ⟨e,fun y z => ?_⟩
  rw [rep_tmul,cyclic,apply_comp,s]
  exact he _

theorem cyclic_stalks {D : Action R F q} (r : Reduction D I a) :
    Stalks D (cyclic I a D) :=
  fun x => cyclic_realizes I a (D.stalk x) D (D.at_point x) (r x)

theorem cyclic_coh {D : Action R F q} (r : QuotientAt D.coh I a) :
    Realizes D.coh (cyclic I a D) :=
  cyclic_realizes I a D.coh D D.on_coh r
end Oka.Grauert.FibreTensor
