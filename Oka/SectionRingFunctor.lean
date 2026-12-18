module

public import Oka.AnalyticSpaceValues
public import Oka.AnalyticSpaceLocal

/-! Global sections of an analytic space as a complex algebra, with functorial pullback and evaluation. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.SectionRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence AnalyticSpace SteinFactor
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {d n : ℕ}

abbrev Obj (X : AnalyticSpace) := Coeff X.R ⊤

scoped instance comm (X : AnalyticSpace) : CommRing (Obj X) :=
  { (inferInstance : Ring (Coeff X.R ⊤)) with mul_comm := X.T.comm }

scoped instance algebra (X : AnalyticSpace) : Algebra ℂ (Obj X) := X.scalars.toAlgebra

def map (f : X ⟶ Y) : Obj Y →ₐ[ℂ] Obj X where
  toRingHom := Transfer.pull f.lift.σ ⊤
  commutes' := f.constants

theorem map_eq (f : X ⟶ Y) (s : Obj Y) :
    map f s = Transfer.pull f.lift.σ ⊤ s := rfl

theorem map_id (X : AnalyticSpace) : map (𝟙 X) = AlgHom.id ℂ (Obj X) := by
  ext s
  rfl

theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) : map (f ≫ g) = (map f).comp (map g) := by
  ext s
  rfl

def eval (x : X) : Obj X →ₐ[ℂ] ℂ where
  toRingHom := (X.residue x).comp (global X.R x)
  commutes' := X.residue_scalar x

theorem eval_eq (x : X) (s : Obj X) :
    eval x s = X.A.val (X.T.map ⊤ s) x :=
  eval_germ X.T (show x ∈ (⊤ : Opens X) from trivial) s

theorem eval_map (f : X ⟶ Y) (s : Obj Y) (x : X) :
    eval x (map f s) = eval (f.base x) s :=
  ((congrArg (X.residue x) (pullAt_global f.lift x s)).symm).trans (f.residue x _)

theorem eval_scalar (x : X) (c : ℂ) : eval x (X.scalars c) = c :=
  X.residue_scalar x c

theorem map_scalar (a : Obj Y →ₐ[ℂ] Obj X) (c : ℂ) : a (Y.scalars c) = X.scalars c :=
  a.commutes c
end Oka.Grauert.AnalyticSpace.SectionRing
