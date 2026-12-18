module

public import Oka.EulerBoundary

/-! Local constancy of the holomorphic Euler characteristic for proper support over a base with local regular parameters. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars)
variable (P : LocalBase.Family D) (flat : ∀ x, FlatOver u M d x)
variable (hr : Coherent S (SheafOfModules.unit S))

include a b hf hM hc flat hr

theorem euler_family : IsLocallyConstant (euler (dimensions u c M P)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p
  obtain ⟨C,hC⟩ := hf.cover a p
  have r : GoodCover R B f C.small C.s.toList := cover_leray C T g
  have k := (r.models u a b hf hM (cover_chart C hC)).pair hr (bounded u) C.mem 0
  exact euler_near b hc hr (on_cover u c d a b hf hM hc P flat C hC) k
    (first_lifts u c d b hf hM (P.equations p) (P.regular p) (fun x _ => flat x)
      C.smallStein C.s.toList)

theorem euler_connected [PreconnectedSpace Y] (x y : Y) :
    euler (dimensions u c M P) x = euler (dimensions u c M P) y :=
  (euler_family u c d a b hf hM hc P flat hr).apply_eq_of_preconnectedSpace x y

theorem family_tail (q : ℕ) :
    UpperSemicontinuous (alternating (dimensions u c M P) q) ∧
      ∀ j : ℤ, AnalyticSubset B {y | j ≤ alternating (dimensions u c M P) q y} :=
  ⟨alternating_upper (calculate u c d a b hf hM hc P flat) hr q,
    alternating_jump (calculate u c d a b hf hM hc P flat) hr q⟩

theorem euler_independent (Q : LocalBase.Family D) :
    euler (dimensions u c M P) = euler (dimensions u c M Q) := by
  have he : dimensions u c M P = dimensions u c M Q :=
    funext fun i => funext fun p => family_independent u c d a b hf hM hc P flat hr Q i p
  rw [he]
end Oka.Grauert.Perfect
