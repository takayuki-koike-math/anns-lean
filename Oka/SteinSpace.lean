module

public import Oka.FiniteTransfer
public import Oka.Polydisc
public import Oka.SecondCoherence

/-! Reduced analytic spaces in terms of a sheaf of functions. The Stein conditions are
holomorphic convexity, point separation and availability of global functions as local coordinates. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}


/-- A sheaf of continuous complex functions, with evaluation on every open set. -/
structure Functions (X : Type) [TopologicalSpace X] where
  R : TopCat.Sheaf RingCat.{0} (TopCat.of X)
  ev : ∀ {U : Opens X}, U → Coeff R U →+* ℂ
  res : ∀ {U W : Opens X} (i : W ≤ U) (x : W) (s : Coeff R U),
    ev x (ρ R i s) = ev ⟨x.val,i x.property⟩ s
  ext : ∀ {U : Opens X} {s t : Coeff R U}, (∀ x : U, ev x s = ev x t) → s = t
  cont : ∀ {U : Opens X} (s : Coeff R U), Continuous (fun x : U => ev x s)

namespace Functions
variable (A : Functions X)

abbrev Global := Coeff A.R (⊤ : Opens X)

def val (s : A.Global) (x : X) : ℂ := A.ev ⟨x,trivial⟩ s

theorem continuous (s : A.Global) : Continuous (A.val s) :=
  (A.cont s).comp (continuous_id.subtype_mk (fun _ => trivial))

def hull (K : Set X) := {p | ∀ (s : A.Global) (r : ℝ),
  (∀ x ∈ K, ‖A.val s x‖ ≤ r) → ‖A.val s p‖ ≤ r}

theorem sub_hull (K : Set X) : K ⊆ A.hull K := fun x hx _ _ h => h x hx

/-- Evaluation in a finite list of global functions. -/
def tuple (s : I → A.Global) (x : X) : I → ℂ := fun i => A.val (s i) x

theorem tuple_cont (s : I → A.Global) : Continuous (A.tuple s) :=
  continuous_pi (fun i => A.continuous (s i))

/-- Ordinary holomorphic functional calculus for a finite tuple of global functions. -/
def Calculus : Prop :=
  ∀ {I : Type} [Fintype I] (s : I → A.Global) (U : Opens X) (g : (I → ℂ) → ℂ),
    (∀ x ∈ U, AnalyticAt ℂ g (A.tuple s x)) →
      ∃ b : Coeff A.R U, ∀ x : U, A.ev x b = g (A.tuple s x)

/-- A germ of a section comes from an ambient germ in these coordinates. -/
def Represents [Fintype I] (s : I → A.Global) (p : X) : Prop :=
  ∀ (U : Opens X) (_hp : p ∈ U) (b : Coeff A.R U), ∃ g : (I → ℂ) → ℂ,
    AnalyticAt ℂ g (A.tuple s p) ∧ ∀ᶠ x in 𝓝 p, ∀ hx : x ∈ U, A.ev ⟨x,hx⟩ b = g (A.tuple s x)

/-- A local coordinate presentation around p. The image of every smaller open
neighbourhood is analytic at the image point. Dimensions may vary with p. -/
structure Coordinates [Fintype I] (s : I → A.Global) (U : Opens X) : Prop where
  inj : InjOn (A.tuple s) U
  inverse : ∀ x ∈ U, ∀ P : X → Prop, (∀ᶠ y in 𝓝 x, P y) →
    ∀ᶠ z in 𝓝 (A.tuple s x), ∀ y ∈ U, A.tuple s y = z → P y
  image : ∀ (W : Opens X), W ≤ U → ∀ p ∈ W,
    Second.AnalyticSetAt (A.tuple s '' (W : Set X)) (A.tuple s p)
  repr : ∀ p ∈ U, A.Represents s p

end Functions

/-- Local embedding formulation of the Stein axioms. No global embedding or
vanishing statement is included. The topological countability hypothesis is
made explicit at the exhaustion step. -/
structure IsStein (A : Functions X) : Prop where
  convex : ∀ K : Set X, IsCompact K → IsCompact (A.hull K)
  separate : ∀ x y : X, x ≠ y → ∃ f : A.Global, A.val f x ≠ A.val f y
  coordinates : ∀ x : X, ∃ (I : Type) (_ : Fintype I) (s : I → A.Global)
    (U : Opens X), x ∈ U ∧ A.Coordinates s U
  calculus : A.Calculus

variable {A : Functions X}

/-- One joint choice of coordinates near a compact set. -/
def Ready [Fintype I] (s : I → A.Global) (K : Set X) : Prop :=
  InjOn (A.tuple s) K ∧ ∀ x ∈ K, ∃ U : Opens X, x ∈ U ∧ A.Coordinates s U

theorem join_equations {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {a : V} {S : Set V} [Fintype I] (g : I → V → ℂ)
    (hg : ∀ i, AnalyticAt ℂ (g i) a) (he : ∀ᶠ x in 𝓝 a, x ∈ S ↔ ∀ i, g i x = 0) :
    Second.AnalyticSetAt S a := by
  let e := Fintype.equivFin I
  refine ⟨_,fun j => g (e.symm j),fun j => hg _,?_⟩
  filter_upwards [he] with x hx
  exact hx.trans ⟨fun h j => h _,fun h i => by simpa using h (e i)⟩

end Oka.Stein
