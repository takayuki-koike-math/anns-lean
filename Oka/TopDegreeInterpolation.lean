module

public import Oka.TopDegreeRestriction
public import Oka.LerayInterpolation

/-! A single cohomology class with prescribed values on a closed discrete family of top fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 77000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

open AnalyticDimension
variable {n d : ℕ} {y : Y} {E : Set Y}
variable (S : IsStein Y.A) (h : ProperSupport f.base M) (m : Coherent X.R M)

theorem evaluate_witness (x : ↥(Cohomology.H X M q)) (v : Cohomology.residue f M q y)
    (w : ↥(Cohomology.group f M q y))
    (r : Forster.fibreValue (M := (image f q).obj M) (edge f M q x) y = v)
    (a : Cohomology.beta f M q y v = w) : evaluate f M q y x = w :=
  (evaluate_apply f M q y x).trans ((congrArg (Cohomology.beta f M q y) r).trans a)

include S h m

theorem prescribe_residue (c : IsClosed E) (t : _root_.IsDiscrete E)
    (u : ∀ y : E, Cohomology.residue f M q y.val) :
    ∃ x : ↥(Cohomology.H X M q), ∀ y : E,
      Forster.fibreValue (M := (image f q).obj M) (edge f M q x) y.val = u y := by
  obtain ⟨s,w⟩ := Forster.prescribe_fibres S (on_support f h m q) c t u
  obtain ⟨x,l⟩ := (bijective_edge S h m q).2 s
  exact ⟨x,fun y => (congrArg (fun z => Forster.fibreValue (M := (image f q).obj M) z y.val)
    l).trans (w y)⟩

theorem interpolate_via (c : IsClosed E) (t : _root_.IsDiscrete E)
    (a : ∀ y : Y, Cohomology.residue f M q y →ₗ[ℂ] ↥(Cohomology.group f M q y))
    (e : ∀ y ∈ E, Function.Surjective (a y))
    (r : ∀ (y : Y) v, evaluate f M q y v =
      a y (Forster.fibreValue (M := (image f q).obj M) (edge f M q v) y))
    (v : ∀ y : E, ↥(Cohomology.group f M q y.val)) :
    ∃ x : ↥(Cohomology.H X M q), ∀ y : E, evaluate f M q y.val x = v y := by
  choose u g using fun y : E => e y y.property (v y)
  obtain ⟨x,l⟩ := prescribe_residue S h m c t u
  exact ⟨x,fun y => (r y x).trans ((congrArg (a y) (l y)).trans (g y))⟩

theorem interpolate (c : IsClosed E) (t : _root_.IsDiscrete E)
    (b : ∀ y ∈ E, Bounded X.A (moduleSupport M ∩ Fiber f.base y) q)
    (v : ∀ y : E, ↥(Cohomology.group f M q y.val)) :
    ∃ x : ↥(Cohomology.H X M q), ∀ y : E, evaluate f M q y.val x = v y := by
  exact interpolate_via S h m c t (Cohomology.beta f M q) (fun y hy => (beta h m (b y hy)).2)
    (evaluate_apply f M q) v

theorem evaluate_onto (b : Bounded X.A (moduleSupport M ∩ Fiber f.base y) q) :
    Function.Surjective (evaluate f M q y) := by
  intro v
  obtain ⟨u,rfl⟩ := (beta h m b).2 v
  obtain ⟨s,r⟩ := Leray.value_onto Y.T Y.scalars Y.atlas
    (RingHom.ext Y.reduce_constant) S (on_support f h m q) y u
  obtain ⟨x,l⟩ := (bijective_edge S h m q).2 s
  refine ⟨x,?_⟩
  exact (evaluate_apply f M q y x).trans (congrArg (Cohomology.beta f M q y)
    ((congrArg (fun z => Forster.fibreValue (M := (image f q).obj M) z y) l).trans
      ((value_eq (N := (image f q).obj M) s y).symm.trans r)))
end Oka.Grauert.AnalyticSpace.TopDegree
