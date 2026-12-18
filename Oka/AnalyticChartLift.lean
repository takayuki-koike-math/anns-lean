module

public import Oka.AnalyticChartClosed

/-! A finite system of holomorphic coordinates lifts throughout a neighbourhood in a local analytic presentation. -/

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
variable {d : ℂ →+* Coeff R ⊤} {b : Atlas B} {a : Atlas D}
variable {j : X → Z} {ν : ∀ x : X, baseStalk D (j x) →+* stalk R x}
variable {m : Layers.Lift T (unthick B) g}
variable {I : Type} [Fintype I] {u : Y → I → ℂ} {v : Z → I → ℂ}

theorem Presentation.lift (h : Presentation T d a j ν x)
    (m : Layers.Lift T (unthick B) g) {u : Y → ℂ} (k : Hol B (f x) u) :
    ∃ v : Z → ℂ, Hol D (j x) v ∧
      ∀ᶠ t in 𝓝 x, pullAt m t (value B (f t) u) = ν t (value D (j t) v) := by
  obtain ⟨r,l⟩ := h.onto (pullAt m x (value B (f x) u))
  obtain ⟨v,hv⟩ := represents r
  refine ⟨v,hv.hol,SectionAt.eq (local_pull m x u k) (h.sections v hv.hol) ?_⟩
  exact l.symm.trans (congrArg (ν x) (value_eq hv).symm)

def Matches (T : Thickening R A) (m : Layers.Lift T (unthick B) g)
    (ν : ∀ x : X, baseStalk D (j x) →+* stalk R x) (u : Y → I → ℂ) (v : Z → I → ℂ)
    (x : X) : Prop :=
  let _ := StalkRing.ring T x
  VectorHol B (f x) u ∧ VectorHol D (j x) v ∧ u (f x) = v (j x) ∧ Agree (pullAt m x) (ν x) u v

theorem matches_of_coordinates (a : Atlas D) (b : Atlas B) (p : Preserves m d b.scalars)
    (r : ∀ w, StalkRing.eval T x (ν x w) = StalkRing.eval (unthick D) (j x) w)
    (c : ∀ w, ν x (scalar a (j x) w) = global R x (d w))
    (k : ∀ i, Hol B (f x) (fun y => u y i))
    (l : ∀ i, Hol D (j x) (fun y => v y i))
    (e : ∀ i, pullAt m x (value B (f x) (fun y => u y i)) =
      ν x (value D (j x) (fun y => v y i))) :
    Matches T m ν u v x := by
  let _ := StalkRing.ring T x
  refine ⟨vector_tuple b k,vector_tuple a l,?_,tuple b a (fun w => (p x w).trans (c w).symm)
    (fun i => rep_value (k i)) (fun i => rep_value (l i)) e⟩
  funext i
  exact (rep_value (k i)).eval.symm.trans ((eval_pullAt m x _).symm.trans
    ((congrArg (StalkRing.eval T x) (e i)).trans ((r _).trans (rep_value (l i)).eval)))

theorem Presentation.lift_vector (h : Presentation T d a j ν x)
    (p : Preserves m d b.scalars) (k : VectorHol B (f x) u) :
    ∃ v : Z → I → ℂ, ∀ᶠ t in 𝓝 x, Matches T m ν u v t := by
  have l (i : I) : Hol B (f x) (fun y => u y i) := k (ContinuousLinearMap.proj i)
  choose w hw he using fun i => h.lift m (l i)
  refine ⟨fun z i => w i z,?_⟩
  have g : ContinuousAt f x := f.hom.continuous.continuousAt
  filter_upwards [h.residue,h.constants,eventually_all.mpr he,
    eventually_all.mpr (fun i => g.eventually (nearby (l i))),
    eventually_all.mpr (fun i => h.cont.eventually (nearby (hw i)))] with t hr hc e k' l'
  exact matches_of_coordinates a b p hr hc k' l' e
end Oka.Grauert.AnalyticChart
