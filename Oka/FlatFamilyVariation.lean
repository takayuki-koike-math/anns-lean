module

public import Oka.FlatFamilyCohomology

/-! Upper semicontinuity and analytic cohomology jump loci for a proper flat family over a possibly singular and nonreduced base. -/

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

include a b hf hM hc flat

omit [SecondCountableTopology Y] in
theorem computes {y : Y} (C : SteinPair A y) (hC : C.Covers f M) (q : ℕ) :
    Computes D c (complex u M C.small C.s.toList) C.base q (h u M c b q) := by
  intro p hp
  exact fibre_rank_flat u c d a b hf hM hc (LocalAdic.coordinates D b p)
    (LocalAdic.coordinates_closed D b p) (fun x _ => flat x) C.smallStein (cover_chart C hC) hp q

theorem calculates (p : Y) : Calculates D c (h u M c b) p := by
  obtain ⟨C,hC⟩ := hf.cover a p
  have r : GoodCover R B f C.small C.s.toList := cover_leray C T g
  exact ⟨_,C.base,_,C.mem,r.models u a b hf hM (cover_chart C hC),bounded u,
    computes u c d a b hf hM hc flat C hC⟩

include hr

theorem upper (q : ℕ) : UpperSemicontinuous (h u M c b q) :=
  (Calculates.consequences (calculates u c d a b hf hM hc flat) hr q).1

theorem jump (q k : ℕ) : AnalyticSubset B {p | k ≤ h u M c b q p} :=
  (Calculates.consequences (calculates u c d a b hf hM hc flat) hr q).2 k

theorem near_vanishing (q : ℕ) (p : Y) (e : h u M c b q p = 0) :
    ∀ᶠ y in 𝓝 p, h u M c b q y = 0 := by
  have ho := (jump u c d a b hf hM hc flat hr q 1).closed.isOpen_compl
  have hp : p ∈ {p | 1 ≤ h u M c b q p}ᶜ := by simp [e]
  filter_upwards [ho.mem_nhds hp] with y hy
  exact Nat.eq_zero_of_not_pos hy
end Oka.Grauert.FlatFamily
