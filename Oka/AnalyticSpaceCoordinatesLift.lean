module

public import Oka.AnalyticSpaceCoordinatesGerms

/-! Local representatives for arbitrary tuples of possibly nilpotent sections. -/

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

abbrev base : TopCat.of X ⟶ TopCat.of (affine I) :=
  SteinFactor.coordinates X.A (fun i => X.T.map ⊤ (s i))

omit [Fintype I] in
theorem base_val (x : X) (i : I) :
    X.residue x (global X.R x (s i)) = (base s x).val i :=
  StalkRing.eval_global X.T _ _

structure At (x : X) (θ : baseStalk (O I) (base s x) →+* X.LocalRing x) : Prop where
  constants : ∀ w, θ (scalar (euclidean_atlas I) (base s x) w) = X.scalarAt x w
  axes : ∀ i, θ (axis (base s x) i) = global X.R x (s i)
  values : ∀ r, X.residue x (θ r) = (space I).residue (base s x) r

theorem at_unique (θ φ : baseStalk (O I) (base s x) →+* X.LocalRing x)
    (h : At s x θ) (k : At s x φ) : θ = φ :=
  unique θ φ h.constants k.constants (fun i => (h.axes i).trans (k.axes i).symm)
    (fun i => (k.values _).trans (axis_value _ i))

theorem lift_tuple (p : AnalyticChart.Presentation X.T X.scalars a j μ x) :
    ∃ u : U → I → ℂ, ∀ᶠ y in 𝓝 x, VectorHol A (j y) u ∧
      ∀ i, μ y (value A (j y) (fun t => u t i)) = global X.R y (s i) := by
  choose r k using fun i => p.onto (global X.R x (s i))
  choose g l using fun i => represents (r i)
  have b (i : I) : SectionAt X.R x (fun y => global X.R y (s i)) :=
    ⟨⊤,trivial,s i,fun _ _ => rfl⟩
  have d (i : I) : ∀ᶠ y in 𝓝 x,
      μ y (value A (j y) (g i)) = global X.R y (s i) :=
    (p.sections _ (l i).hol).eq (b i)
      ((congrArg (μ x) (value_eq (l i))).trans (k i))
  refine ⟨fun y i => g i y,?_⟩
  filter_upwards [eventually_all.mpr d,
    eventually_all.mpr (fun i => p.cont.eventually (nearby (l i).hol))] with y h t
  exact ⟨vector_tuple a t,h⟩
end Coordinates
end Oka.Grauert.AnalyticSpace
