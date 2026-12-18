module

public import Oka.AnalyticChartSections
public import Oka.AnalyticEvaluationLift

/-! Holomorphic functions suffice to recognize and glue maps of stalks into a thickened test space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize RegularSequence AnalyticGerm AnalyticEvaluation
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {D : Functions Z}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {L : TopCat.Sheaf RingCat.{0} (TopCat.of Z)}
variable {x : X} {y : Y} {z : Z}
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : Grauert.Map A B f}
variable {T : Thickening R A} {E : Thickening S B}
variable {P : Opens X} {U : Opens Y}

theorem lift_ext (m n : Layers.Lift T E g) (h : ∀ x, pullAt m x = pullAt n x) : m = n := by
  have w : m.σ = n.σ := by
    apply GermFamily.ext
    intro U r
    apply GermFamily.germ_ext
    intro z
    have d : f z.val ∈ U := z.property
    exact (pullAt_germ m z.val d r).symm.trans
      ((DFunLike.congr_fun (h z.val) _).trans (pullAt_germ n z.val d r))
  cases m
  cases n
  congr

variable (φ : ∀ z : X, baseStalk B (f z) →+* stalk R z)

def Local : Prop :=
  ∀ (x : X) (w : Y → ℂ), Hol B (f x) w →
    SectionAt R x (fun t => φ t (value B (f t) w))

theorem local_pull (u : Layers.Lift T (unthick B) g) :
    Local (pullAt u) :=
  fun _ _ h => SectionAt.pull u (section_value h)

theorem realizable (h : Local φ) : GermFamily.Realizable φ := by
  intro U s z
  obtain ⟨P,hp,a,ha⟩ := h z.val _ (from_section (A := B)
    (show f z.val ∈ U from z.property) s).hol
  let Q := P ⊓ pre f U
  have i : Q ≤ P := inf_le_left
  refine ⟨Q,inf_le_right,⟨hp,z.property⟩,ρ R i a,fun y => ?_⟩
  refine (StalkRing.restrict R i y.property a).trans ((ha y.val y.property.1).trans ?_)
  exact congrArg (φ y.val) (value_eq (from_section (show f y.val ∈ U from y.property.2) s))

def Evaluates (T : Thickening R A) : Prop :=
  ∀ z r, StalkRing.eval T z (φ z r) = StalkRing.eval (unthick B) (f z) r

def glue (g : Grauert.Map A B f) (h : Local φ) (k : Evaluates φ T) :
    Layers.Lift T (unthick B) g where
  σ := GermFamily.morphism (realizable φ h)
  square U s := by
    apply A.ext
    intro z
    have d : f z.val ∈ U := z.property
    rw [g.ev]
    refine (eval_germ T z.property _).symm.trans ?_
    rw [GermFamily.pull_germ (realizable φ h) d s,k,eval_germ]

theorem pull_glue (g : Grauert.Map A B f) (h : Local φ) (k : Evaluates φ T)
    (x : X) : pullAt (glue φ g h k) x = φ x := by
  apply RingHom.ext
  intro r
  obtain ⟨U,_,t,s,rfl⟩ := StalkRing.repr r (show f x ∈ (⊤ : Opens Y) from trivial)
  exact (pullAt_germ (glue φ g h k) x t s).trans
    (GermFamily.pull_germ (realizable φ h) t s)
end Oka.Grauert.AnalyticChart
