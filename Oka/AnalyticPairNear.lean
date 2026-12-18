module

public import Oka.AnalyticPairComputation

/-! The pointwise pairing homomorphisms carry each product function germ to a section on a neighbourhood. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticPair
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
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
variable {a : Atlas A} {h : Atlas H} {j : X → W}
variable {ν : ∀ x : X, baseStalk H (j x) →+* stalk R x}
variable {I J : Type} [Fintype I] [Fintype J]
variable {u : Y → I → ℂ} {v : Z → J → ℂ} {s : W → I → ℂ} {t : W → J → ℂ}
variable {F : (I → ℂ) × (J → ℂ) → ℂ}

variable (θ : ∀ x : X, P b c (f x) (g x) →+* stalk R x)
variable (k : ∀ x, Extends b c m n x (θ x))
variable (e : Preserves m d b.scalars) (p : Preserves n d c.scalars)

include k e p in
theorem near (a : Atlas A) (h : PresentedAt T d x)
    (w : Y × Z → ℂ) (hw : Hol (product b c) (f x,g x) w) :
    SectionAt R x (fun y => θ y (value (product b c) (f y,g y) w)) := by
  obtain ⟨W,_,H,h,j,ν,chart⟩ := h
  obtain ⟨I,U,u,_,i⟩ := exists_model b (f x)
  obtain ⟨J,V,v,_,o⟩ := exists_model c (g x)
  obtain ⟨s,hs⟩ := chart.lift_vector e i.atPoint.coordinates
  obtain ⟨t,ht⟩ := chart.lift_vector p o.atPoint.coordinates
  obtain ⟨F,hF,q⟩ := ambient b c (rep_value hw) i.atPoint o.atPoint
  have hx := hs.self_of_nhds
  have hy := ht.self_of_nhds
  have hl : Hol H (j x) (fun z => F (s z,t z)) := by
    apply AnalyticEvaluation.compose h (vector_pair hx.2.1 hy.2.1)
    change AnalyticAt ℂ F (s (j x),t (j x))
    rw [← hx.2.2.1,← hy.2.2.1]
    exact hF
  have t1 : ContinuousAt (fun y => (f y,g y)) x :=
    (f.hom.continuous.prodMk g.hom.continuous).continuousAt
  have t2 : ContinuousAt (fun y => (u (f y),v (g y))) x :=
    (i.atPoint.cont.comp f.hom.continuous.continuousAt).prodMk_nhds
      (o.atPoint.cont.comp g.hom.continuous.continuousAt)
  apply (chart.sections _ hl).congr
  filter_upwards [chart.residue,chart.constants,hs,ht,t2.eventually hF.eventually_analyticAt,
    t1.eventually q.eventually_nhds,t1.eventually (nearby hw)] with y l c' h1 h2 h3 h4 h5
  exact (compute b c m n a (k y) e l c' h1 h2 h3).symm.trans
    (congrArg (θ y) (value_eq ((rep_value h5).congr h4)))
end Oka.Grauert.AnalyticPair
