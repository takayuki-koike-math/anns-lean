module

public import Oka.CutSlice

/-! Restriction to the ambient graph, surjectivity on the sliced chart, and power series evaluation. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Montel
variable {X : Type} [TopologicalSpace X] {A : Functions X} {M : SheafOfModules.{0} A.R}
variable {U W L : Opens X} {I : Type} [Fintype I]
open scoped Charts Entire Tube
open Charts
variable {k : L ≤ U} {s : Coeff A.R U}
namespace Slice
variable (R : Slice s k)



abbrev cylinder := Tube.E R.D.V
abbrev T := Tube.model R.D.V
abbrev Z := Coeff R.D.base.R R.O
abbrev H := hol R.D.smooth R.O
abbrev G := hol R.D.smooth R.D.whole
abbrev axis := coeffAxis R.f (show R.O ≤ R.D.whole from le_top)

def vert (F : R.cylinder) (v : R.D.V) := Tube.val F (v,R.φ v)

theorem analytic (F : R.cylinder) (v : R.D.V) (h : ‖R.φ v‖ < 1) :
    AnalyticAt ℂ (R.vert F) v :=
  (Tube.analytic F (v,R.φ v) h).comp_of_eq (analyticAt_id.prod (Entire.analytic R.f v)) rfl

def restrict : Trace R.D.base R.O (Tube.base R.D.V) (Tube.whole R.D.V) where
  j p := Tube.pt p.val.val (R.φ p.val.val) p.property
  pull F := by
    have h : AnalyticOnNhd ℂ (R.vert F) (ambientOpen (Entire.domain R.D.V) R.O) := by
      rintro _ ⟨v,hv,rfl⟩
      exact R.analytic _ _ hv
    exact ⟨sectionOfAnalytic _ _ _ h,fun p => Tube.ev _ _ _ p.property⟩

theorem eval (F : R.cylinder) (p : R.O) :
    R.D.base.ev p (R.restrict.map F) = R.vert F p.val.val := by
  rw [R.restrict.ev]
  exact (Tube.ev _ _ _ p.property).symm

theorem small_eval (F : R.cylinder) (p : L) :
    A.ev p (R.small.map (R.restrict.map F)) =
      Tube.val F (R.D.j (Opens.inclusion k p),A.ev (Opens.inclusion k p) s) := by
  rw [R.small.ev,R.eval,vert,φ]
  change Tube.val F (_,Entire.val _ (R.D.j (Opens.inclusion k p))) = _
  rw [R.he]
  rfl

def sectionOf (F : R.D.V × ℂ → ℂ) (h : AnalyticOnNhd ℂ F (tube R.D.V)) :
    R.cylinder :=
  sectionOfAnalytic (tube R.D.V) ⊤ F (by rw [ambientOpen_top]; exact h)

theorem value_section {F : R.D.V × ℂ → ℂ} (h : AnalyticOnNhd ℂ F (tube R.D.V))
    (v : R.D.V) (w : ℂ) (hw : ‖w‖ < 1) :
    Tube.val (R.sectionOf F h) (v,w) = F (v,w) :=
  Tube.ev _ v w hw

theorem onto : Function.Surjective (R.small.map.comp R.restrict.map) := by
  intro a
  obtain ⟨F,hF,he⟩ := R.extend a
  refine ⟨R.sectionOf F hF,A.ext fun p => ?_⟩
  rw [AddMonoidHom.comp_apply,R.small_eval,R.value_section hF _ _ ((R.cut _).mp p.property),he]

theorem power {a : ℕ → R.cylinder} (ha : R.T.zero a) :
    Eval R.H R.axis (Tube.series a) (fun i => R.restrict.map (a i)) := by
  apply (hol_eval R.D.smooth R.openCut ((hol_rapid _ _).mp (Tube.rapid ha))).mpr
  intro i p
  rw [R.eval]
  change HasSum (fun n => R.φ p.val.val ^ n *
    taylor (Tube.val (a i)) n p.val.val) (Tube.val (a i) (p.val.val,R.φ p.val.val))
  exact taylor_sum (Tube.analytic (a i)) p.val.val (z := R.φ p.val.val) p.property

theorem series_onto [Context A] (y : ℕ → Coeff A.R L) (hy : (scalars A L).zero y) :
    ∃ x z, R.G.rapid x ∧ Eval R.H R.axis x z ∧ ∀ i, R.small.map (z i) = y i := by
  let _ := R.T.metric
  let _ := R.H.metric
  have h : R.T.cont (scalars A L) (R.small.map.comp R.restrict.map) :=
    (show Continuous R.small.map from R.small.cont R.D.smooth).comp
      (show Continuous R.restrict.map from R.restrict.cont (Tube.smooth _))
  obtain ⟨a,ha,he⟩ := Space.lift_zero h R.onto hy
  exact ⟨_,_,Tube.rapid ha,R.power ha,he⟩

end Slice

end Oka.Grauert.Cut
