module

public import Oka.AbPointDescent

/-! Degree q cohomology as an additive functor with values in small abelian groups. -/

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

def cohomology (Z : Type) [TopologicalSpace Z] (q : ℕ) :
    AbSheaf Z ⥤ AddCommGrpCat.{0} where
  obj F := AddCommGrpCat.of (F.H q)
  map a := AddCommGrpCat.ofHom (Sheaf.H.map a q)
  map_id F := by
    ext t
    exact Sheaf.H.map_id_apply t
  map_comp a b := by
    ext t
    exact Sheaf.H.map_comp_apply a b t

theorem coh_additive (Z : Type) [TopologicalSpace Z] (q : ℕ) :
    (cohomology Z q).Additive where
  map_add := by
    intro F G a b
    ext t
    exact Sheaf.H.map_add_apply a b t

variable (P : AbSheaf Z ⥤ AddCommGrpCat.{0})

def apply (a : F ⟶ G) : P.obj F →+ P.obj G :=
  (P.map a).hom

theorem apply_id (z : P.obj F) : apply P (𝟙 F) z = z := by
  unfold apply
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem apply_comp (z : P.obj F) : apply P (a ≫ b) z = apply P b (apply P a z) := by
  unfold apply
  rw [CategoryTheory.Functor.map_comp]
  rfl

theorem apply_cohomology (q : ℕ) (z : F.H q) :
    apply (cohomology Z q) a z = Sheaf.H.map a q z := rfl

theorem apply_stalk (z : V x F) : apply (functor x) a z = map x a z := rfl
end Oka.Grauert.AbPoint
