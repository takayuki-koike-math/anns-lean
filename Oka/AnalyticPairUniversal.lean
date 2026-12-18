module

public import Oka.AnalyticPairNear

/-! The analytic product has its universal property on actual sheaves for locally presented, possibly nonreduced test spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticPair
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open Transfer Stein AnalyticSheaf StalkRing Normalize RegularSequence AnalyticGerm AnalyticEvaluation ProductGerm Cartesian AnalyticChart
variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
variable {A : Functions X} {B : Functions Y} {D : Functions Z} {H : Functions W}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {T : Thickening R A}
variable {d : ℂ →+* Coeff R ⊤}
variable {x : X} {y : Y} {z : Z}
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : TopCat.of X ⟶ TopCat.of Z}
variable {l : Grauert.Map A B f} {r : Grauert.Map A D g}
variable (b : Atlas B) (c : Atlas D)
variable (m : Layers.Lift T (unthick B) l) (n : Layers.Lift T (unthick D) r)

variable (a : Atlas A)
abbrev Target := Layers.Lift T (unthick (product b c)) (pairMap b c a l r)

def Projects (w : Target (T := T) (l := l) (r := r) b c a) : Prop :=
  ∀ x : X, Extends b c m n x (pullAt w x)

theorem ext {w v : Target (T := T) (l := l) (r := r) b c a}
    (h : Projects b c m n a w) (k : Projects b c m n a v) : w = v :=
  lift_ext _ _ fun x => unique b c m n a (h x) (k x)

theorem preserves (w : Target (T := T) (l := l) (r := r) b c a)
    (k : Projects b c m n a w) (e : Preserves m d b.scalars) :
    Preserves w d (Cartesian.atlas b c).scalars := by
  intro x u
  have t := (rep_fst b c (g x) (x := f x) (rep_const b u)).unique
    (rep_const (Cartesian.atlas b c) u)
  exact (congrArg (pullAt w x) t.symm).trans (((k x).1 _).trans (e x u))

variable (h : Presented T d) (e : Preserves m d b.scalars) (p : Preserves n d c.scalars)

include h e p in
theorem universal :
    ∃! w : Target (T := T) (l := l) (r := r) b c a, Projects b c m n a w := by
  choose θ k using fun x => (extension b c m n a (h x) e p).exists
  have t : AnalyticChart.Local (f := pairArrow f g) (B := product b c) θ :=
    fun x => near b c m n θ k e p a (h x)
  have u : Evaluates (f := pairArrow f g) (B := product b c) θ T :=
    fun x => residue b c m n (k x)
  let w : Target (T := T) (l := l) (r := r) b c a :=
    AnalyticChart.glue (f := pairArrow f g) (B := product b c) (T := T) θ (pairMap b c a l r) t u
  have hw : Projects b c m n a w := by
    intro x
    have e' : pullAt w x = θ x := AnalyticChart.pull_glue (f := pairArrow f g)
      (B := product b c) (T := T) θ (pairMap b c a l r) t u x
    exact (congrArg (Extends b c m n x) e').mpr (k x)
  exact ⟨w,hw,fun v hv => ext b c m n a hv hw⟩

def lift : Target (T := T) (l := l) (r := r) b c a :=
  (universal b c m n a h e p).exists.choose

theorem lift_projects : Projects b c m n a (lift b c m n a h e p) :=
  (universal b c m n a h e p).exists.choose_spec

theorem lift_preserves : Preserves (lift b c m n a h e p) d (Cartesian.atlas b c).scalars :=
  preserves b c m n a _ (lift_projects b c m n a h e p) e
end Oka.Grauert.AnalyticPair
