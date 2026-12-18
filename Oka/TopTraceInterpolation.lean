module

public import Oka.TopTraceSubspace

/-! Above the relative cohomological dimension arbitrary classes on all prescribed primary jets lift simultaneously. No flatness or coherence of the base unit is needed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TopTrace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower Stein.Open Locality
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

open TraceInterpolation CohomologicalDimension

include c a b hs hf hM r

theorem universal (e : ∀ y ∈ E, Adic.AtMost u q y (moduleSupport M)) :
    FibreInterpolation.Universal u q d M E := by
  intro P ep lp j
  apply (TraceInterpolation.onto_iff u q c d a b hs hf hM r P ep lp j).mpr
  exact fun y => lifts u q c y.val d a b hf hM (lp y) (e y y.property) (j y)

theorem relative (e : ∀ y ∈ E, CohomologicalDimension.relative M y a hf ≤ q) :
    FibreInterpolation.Universal u q d M E :=
  universal u q c d a b hs hf hM r fun y hy => (relative_le u M q y a b hf).mp (e y hy)

theorem closed (e : ∀ y ∈ E, CohomologicalDimension.relative M y a hf ≤ q) :
    Function.Surjective (FibreInterpolation.family u q d M E) :=
  FibreInterpolation.necessary u q c d a b hs hf hM r (relative u q c d a b hs hf hM r e)

theorem prescribe (e : ∀ y ∈ E, CohomologicalDimension.relative M y a hf ≤ q)
    (v : ∀ y : E, level u q y.val d (TraceFormal.pointIdeal D y.val) M (n y)) :
    ∃ x : (under M).H q, ∀ y : E, pointJet u q y.val d M (n y) x = v y := by
  obtain ⟨x,hx⟩ := relative u q c d a b hs hf hM r e
    (fun y => TraceFormal.pointIdeal D y.val) (fun y => at_point D y.val)
    (fun y => TraceFormal.point_local D b y.val) n v
  exact ⟨x,fun y => congrFun hx y⟩
end Oka.Grauert.TopTrace
