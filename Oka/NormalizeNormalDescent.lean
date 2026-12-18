module

public import Oka.NormalizeDescendsAt
public import Oka.NormalizeUniversal

/-! A normal dominant source detects non-normal points by a failure of descent. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

/-- If all holomorphic functions descend over the fibre of a dominant map
from a normal source, then the base point is normal. -/
theorem DescendsAt.normal (t : DescendsAt u p) (a : Atlas A) (c : Atlas B)
    (d : Dense (normalPart A j)) (n : Normal B) (s : Function.Surjective j) :
    NormalAt A p := by
  intro f hf
  let l := factor a c u d n
  let r (y : Y) := (l y).val f
  have i (y : Y) (hy : j y = p) : Hol B y r :=
    liftPoint_hol a c u d n (by rwa [hy])
  obtain ⟨g,hg,w⟩ := t r i
  refine ⟨g,hg,eventually_nhdsWithin_iff.mpr ?_⟩
  filter_upwards [w,hf.near] with x hx k e
  obtain ⟨y,rfl⟩ := s x
  have z : (l y).base = j y := factor_base a c u d n y
  have m : Hol A (l y).base f := by rw [z]; exact k.hol e
  exact (congrArg f z).symm.trans (((l y).eval_hol m).symm.trans (hx y rfl).symm)
end Oka.Grauert.Normalize
