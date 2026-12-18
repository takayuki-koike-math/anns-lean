module

public import Oka.AnalyticSpaceCoordinatesAt
public import Oka.AnalyticSpaceMaps

/-! Morphisms to a finite affine space represent tuples of global sections, including nilpotents. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Normalize AnalyticGerm AnalyticEvaluation SteinFactor Cartan


namespace Coordinates
variable {X Y Z W : AnalyticSpace}
variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
variable {A : Functions U} {B : Functions V}
variable {I : Type} [Fintype I]
variable (s : I → Coeff X.R ⊤) {x : X}
variable {a : Atlas A} {j : X → U} {μ : ∀ y : X, baseStalk A (j y) →+* X.LocalRing y}
variable {u : U → I → ℂ}

theorem data : MorphismData (X := X) (Y := space I) (base s) (germs s) where
  sections := AnalyticChart.realizable (B := O I) (f := base s) (germs s) (sections s)
  values x := (at_germs s x).values
  constants x := (at_germs s x).constants

def morphism : X ⟶ space I := (data s).morphism

theorem morphism_axes (x : X) (i : I) :
    (morphism s).stalkMap x (axis (base s x) i) = global X.R x (s i) :=
  (DFunLike.congr_fun ((data s).stalkMap x) _).trans ((at_germs s x).axes i)

def tuple (f : X ⟶ space I) (i : I) : Coeff X.R ⊤ := pull f.lift.σ ⊤ (coord i)

theorem tuple_germ (f : X ⟶ space I) (x : X) (i : I) :
    f.stalkMap x (axis (f.base x) i) = global X.R x (tuple f i) :=
  pullAt_global f.lift x (coord i)

theorem tuple_morphism : tuple (morphism s) = s := by
  funext i
  apply GermFamily.germ_ext
  intro x
  exact (tuple_germ (morphism s) x.val i).symm.trans (morphism_axes s x.val i)

theorem tuple_point (f : X ⟶ space I) (x : X) : f.base x = base (tuple f) x :=
  Subtype.ext (funext fun i => (axis_value _ i).symm.trans
    ((f.residue x _).symm.trans ((congrArg (X.residue x) (tuple_germ f x i)).trans
      (base_val (tuple f) x i))))

theorem at_axis (f : X ⟶ space I) (x : X) {p : affine I} (e : f.base x = p) (i : I) :
    f.atPoint x e (axis p i) = global X.R x (tuple f i) := by
  subst p
  exact tuple_germ f x i

theorem morphism_tuple (f : X ⟶ space I) : morphism (tuple f) = f := by
  symm
  apply ext_at (g := morphism (tuple f)) (tuple_point f)
  intro x
  exact unique (X := X) (p := base (tuple f) x) _ _
    (at_scalar f x (tuple_point f x)) ((morphism (tuple f)).scalar x)
    (fun i => (at_axis f x (tuple_point f x) i).trans (morphism_axes (tuple f) x i).symm)
    (fun i => ((morphism (tuple f)).residue x _).trans (axis_value _ i))

def equivalence (X : AnalyticSpace) (I : Type) [Fintype I] :
    (X ⟶ space I) ≃ (I → Coeff X.R ⊤) where
  toFun := tuple
  invFun := morphism
  left_inv := morphism_tuple
  right_inv := tuple_morphism

theorem tuple_comp (f : X ⟶ space I) (g : W ⟶ X) (i : I) :
    tuple (g ≫ f) i = pull g.lift.σ ⊤ (tuple f i) := rfl
end Coordinates
end Oka.Grauert.AnalyticSpace
