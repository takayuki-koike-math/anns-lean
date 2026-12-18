module

public import Oka.AnalyticEqualizerLocal
public import Oka.ClosedQuotientInclusion
public import Oka.AnalyticComposition

/-! The analytic coincidence space with its full quotient sheaf, including nilpotents. -/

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

abbrev carrier := zeros (equations g h)

theorem mem : x ∈ carrier g h ↔ j x = k x := proper_iff g h

theorem agree (p : carrier g h) : j p.val = k p.val := (mem g h).mp p.property

abbrev sheaf := ClosedQuotient.sheaf (unthick A) (equations g h) (carrier g h)

variable [T2Space Y] (a : Atlas A) (b : Atlas B)

abbrev thick := ClosedQuotient.thick (unthick A) (equations g h) a (local_equations g h a b)

abbrev embed := ClosedQuotient.inclusionLift (unthick A) (equations g h) a
  (local_equations g h a b)

abbrev quotient (p : carrier g h) :
    baseStalk A p.val →+* stalk (sheaf g h) p :=
  pullAt (embed g h a b) p

theorem surjective (p : carrier g h) :
    Function.Surjective (quotient g h a b p) :=
  ClosedQuotient.pull_surjective (unthick A) _ a (local_equations g h a b) p

theorem kernel (p : carrier g h) :
    RingHom.ker (quotient g h a b p) = equations g h p.val :=
  ClosedQuotient.pull_kernel (unthick A) _ a (local_equations g h a b) p

theorem agree_stalk (p : carrier g h) {f : Y → ℂ}
    {r : baseStalk B (j p.val)} {s : baseStalk B (k p.val)}
    (hr : Rep B r f) (hs : Rep B s f) :
    quotient g h a b p (onStalk g p.val r) =
      quotient g h a b p (onStalk h p.val s) :=
  (to_ker g h (agree g h p) (quotient g h a b p)).mp (kernel g h a b p).ge f r s hr hs

include a b in
theorem locally_compact [LocallyCompactSpace X] : LocallyCompactSpace (carrier g h) :=
  ClosedQuotient.locally_compact (unthick A) _ a (local_equations g h a b)

include a b in
theorem atlas [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] :
    Atlas (A.induced (carrier g h)) :=
  ClosedQuotient.atlas (unthick A) _ a (local_equations g h a b)
end Oka.Grauert.AnalyticEqualizer
