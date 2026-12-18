module

public import Oka.CurveRegular
public import Oka.StalkBaseDimension

/-! The fibre numbers and base change for a family over a coordinate domain in the complex line. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening Cartan Serre Parameter
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {T : Thickening R A} {g : Map A B f}
variable (c : Coordinate B) (u : Layers.Lift T (unthick B) g)
variable (M : SheafOfModules.{0} R) (q : ℕ) (a : Atlas A)
variable (h : ∀ p, Regular u M (c.parameter p))
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (hf : ProperSupport f M) (hM : Coherent R M)


/-- Ordinary sheaf cohomology of the quotient by the pulled back coordinate difference. -/
abbrev numbers (p : Y) := hdim u M (c.parameter p) q c.atlas.scalars

def BijectiveAt (p : Y) : Prop :=
  let _ := complexModule ((pull u.σ ⊤).comp c.atlas.scalars) (fibre u M (c.parameter p)) q
  Function.Bijective (stalkMap u M (c.parameter p) q a c.atlas (c.only p) c.atlas.scalars)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
include h in
theorem bijective_iff (p : Y) :
    BijectiveAt c u M q a p ↔ Function.Injective (mult c (Parameter.image u M (q+1)) p) :=
  stalk_iff u M _ q a c.atlas (c.only p) c.atlas.scalars (h p)

omit [T1Space Y] in
include c a hf hM in
theorem coherent : Coherent B.R (Parameter.image u M q) := by
  let _ := c.model.embedding.t2Space
  let _ := c.embedding.locallyCompactSpace
  let _ := c.model.embedding.secondCountableTopology
  exact grauert_on_support u a c.atlas hf hM q

include a hf hM h

theorem numbers_eq (p : Y) :
    numbers c u M q p = size c (Parameter.image u M q) p +
      defect c (Parameter.image u M (q+1)) p :=
  stalk_dimension u M _ q a c.atlas (c.only p) c.atlas.scalars (h p) (by ext; rfl) hf hM

theorem size_le_numbers (p : Y) :
    size c (Parameter.image u M q) p ≤ numbers c u M q p := by
  rw [numbers_eq c u M q a h hf hM p]
  exact Nat.le_add_right _ _

theorem numbers_eq_iff (p : Y) :
    numbers c u M q p = size c (Parameter.image u M q) p ↔ BijectiveAt c u M q a p :=
  no_jump_iff u M _ q a c.atlas (c.only p) c.atlas.scalars (h p) (by ext; rfl) hf hM

end Oka.Grauert.Curve
