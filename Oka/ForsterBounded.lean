module

public import Oka.ForsterStalk
public import Oka.AnalyticSpaceEquationsFunctions
public import Oka.AmbientBanach
public import Oka.CutScalarPull

/-! Bounded holomorphic functions on a coordinate domain, viewed continuously in the analytic structure sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace AnalyticSpace.Coordinates SteinFactor
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {V W : Opens (Coordinates.space I)} {U : Opens X}

abbrev B (V : Opens (Coordinates.space I)) := BoundedHolomorphic (domain V)

def loc (x : V) : domain V := ⟨x.val.val,x.property⟩

theorem rep (b : B V) :
    ∃ s : Coeff (O I).R V, ∀ x : V, (O I).ev x s = b.val (loc x) := by
  obtain ⟨s,h⟩ := (euclidean I).pull V b.function (fun x hx => b.analytic x.val hx)
  exact ⟨s,fun x => (h x).trans (b.function_apply (loc x))⟩

def bounded (V : Opens (Coordinates.space I)) : B V →+* Coeff (O I).R V where
  toFun b := (rep b).choose
  map_one' := (O I).ext fun x => by rw [(rep _).choose_spec,map_one]; rfl
  map_mul' b d := (O I).ext fun x => by
    rw [(rep _).choose_spec,map_mul,(rep b).choose_spec,(rep d).choose_spec]; rfl
  map_zero' := (O I).ext fun x => by rw [(rep _).choose_spec,map_zero]; rfl
  map_add' b d := (O I).ext fun x => by
    rw [(rep _).choose_spec,map_add,(rep b).choose_spec,(rep d).choose_spec]; rfl

theorem bounded_loc (b : B V) (x : V) :
    (O I).ev x (bounded V b) = b.val (loc x) := (rep b).choose_spec x

theorem bounded_scalar (V : Opens (Coordinates.space I)) (z : ℂ) :
    bounded V (algebraMap ℂ (B V) z) = const (euclidean_atlas I) V z := by
  apply (O I).ext
  intro x
  rw [bounded_loc,ev_const]
  rfl

open scoped Cut.Charts

theorem bounded_cont [Cut.Charts.Context (O I)] (V : Opens (Coordinates.space I)) :
    Continuous (bounded V) := by
  apply by_values (bounded V).toAddMonoidHom
  intro x
  change Continuous (fun b => (O I).ev x (bounded V b))
  simp only [bounded_loc]
  exact BoundedHolomorphic.cont_eval _
end Oka.Grauert.Forster
