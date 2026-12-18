module

public import Oka.HyperTermJump
public import Mathlib.Algebra.Homology.Double

/-! A two-term complex representing evaluation in a given degree, with the identity as differential. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 134000
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {i j : ℤ} (e : i+1 = j) (X : C)

def disk : CochainComplex.Plus C := by
  let h : (ComplexShape.up ℤ).Rel i j := e
  refine ⟨double (𝟙 X) h, i,(CochainComplex.isStrictlyGE_iff _ _).mpr ?_⟩
  intro k v
  exact isZero_double_X (𝟙 X) h k (by omega) (by omega)

def sourceIso : (disk e X).obj.X i ≅ X :=
  doubleXIso₀ (𝟙 X) (show (ComplexShape.up ℤ).Rel i j from e)

def targetIso : (disk e X).obj.X j ≅ X :=
  doubleXIso₁ (𝟙 X) (show (ComplexShape.up ℤ).Rel i j from e) (by omega)

theorem disk_d :
    (disk e X).obj.d i j = (sourceIso e X).hom ≫ (targetIso e X).inv := by
  exact (double_d (𝟙 X) (show (ComplexShape.up ℤ).Rel i j from e) (by omega)).trans
    (by rw [id_comp]; rfl)

variable (K : CochainComplex.Plus C) {X}

def diskLift (v : X ⟶ K.obj.X i) : disk e X ⟶ K :=
  ObjectProperty.homMk (mkHomFromDouble (f := 𝟙 X)
    (show (ComplexShape.up ℤ).Rel i j from e) (by omega)
    v (v ≫ K.obj.d i j) (by rw [id_comp]) (by intros; rw [assoc,d_comp_d,comp_zero]))

theorem lift_source (v : X ⟶ K.obj.X i) :
    (diskLift e K v).hom.f i = (sourceIso e X).hom ≫ v :=
  mkHomFromDouble_f₀ _ _ _ _ (by rw [id_comp]) (by intros; rw [assoc,d_comp_d,comp_zero])

theorem lift_target (v : X ⟶ K.obj.X i) :
    (diskLift e K v).hom.f j = (targetIso e X).hom ≫ v ≫ K.obj.d i j :=
  mkHomFromDouble_f₁ _ _ _ _ (by rw [id_comp]) (by intros; rw [assoc,d_comp_d,comp_zero])
end Oka.Grauert.Hyper.Terms
