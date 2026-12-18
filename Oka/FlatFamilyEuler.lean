module

public import Oka.FlatFamilyVariation

/-! The Euler characteristic of closed fibres is locally constant, without a smoothness or reducedness assumption on the base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FlatFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase _root_.Oka.Grauert.Perfect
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
variable (flat : ∀ x, FlatOver u M d x)
variable (hr : Coherent S (SheafOfModules.unit S))

variable (M) in
abbrev chi := Perfect.euler (h u M c b)

include a b hf hM hc flat hr

theorem euler : IsLocallyConstant (chi u M c b) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p
  obtain ⟨C,hC⟩ := hf.cover a p
  have r : GoodCover R B f C.small C.s.toList := cover_leray C T g
  have k := (r.models u a b hf hM (cover_chart C hC)).pair hr (bounded u) C.mem 0
  let _ := StalkRing.ring D p
  exact euler_near b hc hr (computes u c d a b hf hM hc flat C hC) k
    (first_matrix (flat_terms u c d b hf hM (fun x _ => flat x) C.smallStein C.s.toList)
      (initial_zero u M C.small C.s.toList c p) _)

theorem euler_eq [PreconnectedSpace Y] (x y : Y) :
    chi u M c b x = chi u M c b y :=
  (euler u c d a b hf hM hc flat hr).apply_eq_of_preconnectedSpace x y

theorem partial_upper (q : ℕ) :
    UpperSemicontinuous (partialEuler (h u M c b) q) :=
  Perfect.partial_upper (calculates u c d a b hf hM hc flat) hr (euler u c d a b hf hM hc flat hr) q

theorem partial_jump (q : ℕ) (j : ℤ) :
    AnalyticSubset B {y | j ≤ partialEuler (h u M c b) q y} :=
  Perfect.partial_jump (calculates u c d a b hf hM hc flat) hr (euler u c d a b hf hM hc flat hr) q j

omit hr in
theorem euler_finite (p : Y) :
    ∃ m, ∀ᶠ y in 𝓝 p, (∀ i ≥ m, h u M c b i y = 0) ∧
      chi u M c b y = ∑ i ∈ Finset.range m, (-1 : ℤ) ^ i * (h u M c b i y : ℤ) := by
  obtain ⟨m,w⟩ := (calculates u c d a b hf hM hc flat p).bound
  exact ⟨m,w.mono fun _ e => ⟨e,Perfect.euler_sum e⟩⟩
end Oka.Grauert.FlatFamily
