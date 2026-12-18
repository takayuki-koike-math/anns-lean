module

public import Oka.FlatFamilyInitial

/-! Fibre cohomology, base change and its numerical dimension for an arbitrary analytic base. -/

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

variable (M)

abbrev H (q : ℕ) (p : Y) := LocalAdic.cohomology u M q c p (LocalAdic.coordinates D b p) 1

def h (q : ℕ) (p : Y) := Module.finrank ℂ (H u M c b q p)

abbrev beta (q : ℕ) (p : Y) :=
  LocalAdic.change u M q c p (LocalAdic.coordinates D b p) a (LocalAdic.coordinates_closed D b p) 1

include a b hf hM hc

omit [SecondCountableTopology Y] in
theorem finite (q : ℕ) (p : Y) : FiniteDimensional ℂ (H u M c b q p) :=
  LocalAdic.finite_level u M q c p (LocalAdic.coordinates D b p) a b hf hM
    (LocalAdic.coordinates_closed D b p) hc 1

include hr in
theorem dimension (p : Y) (k : FlatAlong u M p d)
    (P : Equations S p (maximal D p)) (only : P.closedAt D) (q : ℕ) :
    h u M c b q p = Module.finrank ℂ (LocalAdic.cohomology u M q c p P 1) :=
  dimension_independent_flat u c d a b hf hM hc hr k (LocalAdic.coordinates D b p) P
    (LocalAdic.coordinates_closed D b p) only q
end Oka.Grauert.FlatFamily
