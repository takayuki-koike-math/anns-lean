module

public import Oka.FibreInterpolationBeta

/-! On a discrete set of flat fibres, surjectivity of the ordinary closed-fibre evaluation characterizes simultaneous interpolation of arbitrary jets of all primary types. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreInterpolation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower RegularSequence TraceInterpolation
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
variable (hr : Coherent S (SheafOfModules.unit S)) (k : ∀ y ∈ E, FlatAlong u M y d)

def Universal (M : SheafOfModules.{0} R) (E : Set Y) : Prop :=
  ∀ A' : E → Ideals S, (∀ y : E, Locality.AtPoint D y.val (A' y y.val)) →
    (∀ y : E, Local (A' y)) → ∀ n : E → ℕ,
    Function.Surjective (TraceInterpolation.evaluate u (M := M) q d A' n)

include c a b hs hf hM r

theorem first_test :
    Function.Surjective (family u q d M E) ↔
      Function.Surjective (TraceInterpolation.evaluate u (M := M) q d
        (fun y : E => TraceFormal.pointIdeal D y.val) (fun _ => 1)) := by
  rw [onto u q c d a b hs hf hM r,
    TraceInterpolation.onto_iff u q c d a b hs hf hM r (fun y => TraceFormal.pointIdeal D y.val)
      (fun y => at_point D y.val) (fun y => TraceFormal.point_local D b y.val)]
  constructor
  · exact fun h y => (TraceStability.first u q y.val d M).mpr (h y.val y.property)
  exact fun h y hy => (TraceStability.first u q y d M).mp (h ⟨y,hy⟩)

theorem necessary (t : Universal u q d M E) :
    Function.Surjective (family u q d M E) :=
  (first_test u q c d a b hs hf hM r).mpr (t (fun y => TraceFormal.pointIdeal D y.val)
    (fun y => at_point D y.val) (fun y => TraceFormal.point_local D b y.val) _)

include hr k

theorem sufficient (h : Function.Surjective (family u q d M E)) :
    Universal u q d M E := by
  intro P ep lp j
  apply (TraceInterpolation.onto_iff u q c d a b hs hf hM r P ep lp j).mpr
  intro y
  have t := (onto u q c d a b hs hf hM r).mp h y.val y.property
  exact ((TraceChange.universal u q c y.val d a b hf hM hr (k y.val y.property)).mp t
    _ ((lp y).pow D (j y))).1

theorem universal_iff :
    Universal u q d M E ↔ Function.Surjective (family u q d M E) :=
  ⟨necessary u q c d a b hs hf hM r,sufficient u q c d a b hs hf hM r hr k⟩

theorem universal_beta :
    Universal u q d M E ↔ ∀ y ∈ E, Function.Surjective (FlatFamily.beta u M c a b q y) :=
  (universal_iff u q c d a b hs hf hM r hr k).trans (onto_beta u q c d a b hs hf hM r)
end Oka.Grauert.FibreInterpolation
