module

public import Oka.TraceInterpolationTest

/-! An arbitrary number of compatible finite pieces can be prescribed at each of a closed discrete family of fibres. All orders at all base points together detect global classes. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceInterpolation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower TraceRestriction
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B) (hs : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable {P Q : Ideals S} (l : Local P)
variable (r : Remmert.Isolated E) (A' : E → Ideals S)
variable (hA : ∀ y : E, Locality.AtPoint D y.val (A' y y.val))
variable (lA : ∀ y : E, Local (A' y)) (n : E → ℕ)

open TraceFormal

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem at_point (D : Thickening S B) (p : Y) :
    Locality.AtPoint D p (pointIdeal D p p) := by
  rw [pointIdeal,along_point]
  exact Locality.maximal_atPoint D p

abbrev pointJet (M : SheafOfModules.{0} R) (n : ℕ) :=
  jet u q p d (pointIdeal D p) M n

include c a b hs hf hM

include r in
theorem prescribe (t : ∀ y : E, pointSystem u q y.val d b M) :
    ∃ x : (under M).H q, ∀ y : E, ∀ i ≤ n y,
      pointJet u q y.val d M i x =
        ev u q y.val d M (point_local D b y.val) i (t y) :=
  threads_at u q c d a b hs hf hM r (fun y => pointIdeal D y.val)
    (fun y => at_point D y.val) (fun y => point_local D b y.val) n t

theorem ext (x y : (under M).H q) :
    x = y ↔ ∀ (p : Y) (n : ℕ), pointJet u q p d M n x = pointJet u q p d M n y :=
  (TraceRestriction.ext u q c a b hs hf hM x y).trans
    (forall_congr' fun p => germ_ext u q c p d a b hf hM (value f q p M x) (value f q p M y))

theorem ext_on (he : moduleSupport (im u.σ M q) ⊆ E) (x y : (under M).H q) :
    x = y ↔ ∀ p ∈ E, ∀ n : ℕ, pointJet u q p d M n x = pointJet u q p d M n y :=
  (TraceRestriction.ext_on u q c a b hs hf hM he x y).trans
    (forall_congr' fun p => forall_congr' fun _ =>
      germ_ext u q c p d a b hf hM (value f q p M x) (value f q p M y))
end Oka.Grauert.TraceInterpolation
