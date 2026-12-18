module

public import Oka.AnalyticEqualizerAgreement
public import Oka.ClosedQuotientAnalyticFactor

/-! Universal property of the nonreduced analytic equalizer for arbitrary thick test spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticEqualizer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize Cartan AnalyticGerm RegularSequence IdealFamily
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {x : X} {y : Y} {I : Type}
variable {j k : TopCat.of X ⟶ TopCat.of Y} (g : Map A B j) (h : Map A B k)
variable {Z : Type} [TopologicalSpace Z] {C : Functions Z}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Z)} {T : Thickening S C}
variable {f : TopCat.of Z ⟶ TopCat.of X} {l : Map C A f}
variable (u : Layers.Lift T (unthick A) l) (t : ∀ z : Z, j (f z) = k (f z))
variable [T2Space Y] (a : Atlas A) (b : Atlas B)

theorem equalizes : Agree g h (embed g h a b) (agree g h) :=
  agreement_of_kernel g h _ _ fun p => (kernel g h a b p).ge

omit [T2Space Y] in
include t in
theorem lands (z : Z) : f z ∈ carrier g h := (mem g h).mpr (t z)

abbrev into := ClosedQuotient.intoMap (f := f) (lands g h t) l

/-- Every agreeing map descends uniquely. The reduced map to the closed
space is prescribed by its values, while the sheaf morphism is a conclusion. -/
theorem universal :
    (∃! v : Layers.Lift T (thick g h a b) (into g h (l := l) t),
      ClosedQuotient.Factors (unthick A) (equations g h) (lands g h t) u.σ v.σ) ↔
      Agree g h u t :=
  (ClosedQuotient.lift_iff (unthick A) (equations g h) u a (local_equations g h a b)
    (lands g h t)).trans (agreement_iff g h u t).symm

def descend (w : Agree g h u t) :
    Layers.Lift T (thick g h a b) (into g h (l := l) t) :=
  ClosedQuotient.descend (unthick A) (equations g h) u a (local_equations g h a b)
    (lands g h t) (kernel_of_agreement g h u t w)

theorem descend_stalk (w : Agree g h u t) (z : Z) (r : baseStalk A (f z)) :
    pullAt (descend g h u t a b w) z
      (quotient g h a b ⟨f z,lands g h t z⟩ r) = pullAt u z r :=
  ClosedQuotient.descend_germ (unthick A) (equations g h) u a (local_equations g h a b)
    (lands g h t) (kernel_of_agreement g h u t w) z r
end Oka.Grauert.AnalyticEqualizer
