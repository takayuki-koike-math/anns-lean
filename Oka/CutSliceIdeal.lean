module

public import Oka.CutSliceMap

/-! Solving the extension problem inside the kernel of restriction to the entire vertical cylinder. -/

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



def ideal : AddSubgroup R.cylinder where
  carrier := {a | ∀ p : U, ∀ w : ℂ, ∀ hw : ‖w‖ < 1,
    (Tube.base R.D.V).ev (Tube.pt (R.D.j p) w hw) a = 0}
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' := fun ha hb p w hw => by rw [map_add,ha p w hw,hb p w hw,zero_add]
  neg_mem' := fun ha p w hw => by rw [map_neg,ha p w hw,neg_zero]

theorem ideal_closed : let _ := R.T.metric; IsClosed (R.ideal : Set R.cylinder) := by
  let _ := R.T.metric
  apply isClosed_of_closure_subset
  intro x hx p w hw
  exact closure_minimal (s := (R.ideal : Set R.cylinder)) (fun _ h => h p w hw) (isClosed_eq
    (hol_cont_ev (Tube.smooth R.D.V) (Tube.pt (R.D.j p) w hw)) continuous_const) hx

theorem ideal_maps (F : R.cylinder) (h : F ∈ R.ideal) :
    R.small.map (R.restrict.map F) = 0 := by
  apply A.ext
  intro p
  have he := (R.cut (Opens.inclusion k p)).mp p.property
  rw [map_zero,R.small_eval,Tube.ev _ _ _ he]
  exact h _ _ _

def repr (z : R.Z) := functionOfSection (Entire.domain R.D.V) R.O (E := R.D.V) z

theorem repr_eval (z : R.Z) (p : R.O) : R.repr z p.val.val = R.D.base.ev p z :=
  functionOfSection_value (Entire.domain R.D.V) R.O z p

theorem repr_analytic (z : R.Z) (v : R.D.V) (hv : ‖R.φ v‖ < 1) :
    AnalyticAt ℂ (R.repr z) v :=
  functionOfSection_analytic (Entire.domain R.D.V) R.O z v ⟨⟨v,trivial⟩,hv,rfl⟩

theorem repr_zero (z : R.Z) (hz : R.small.map z = 0) :
    ∀ v ∈ range R.D.j, ‖R.φ v‖ < 1 → R.repr z v = 0 := by
  rintro _ ⟨p,rfl⟩ hp
  rw [φ,R.he] at hp
  let x : L := ⟨p.val,(R.cut p).mpr hp⟩
  exact (R.repr_eval z (R.small.j x)).trans ((R.small.ev x z).symm.trans
    (by rw [hz,map_zero]))

theorem ideal_onto (z : R.Z) (hz : R.small.map z = 0) :
    ∃ F ∈ R.ideal, R.restrict.map F = z := by
  obtain ⟨F,hF,h0,hf⟩ := interpolate R.ha (Entire.analytic R.f)
    (R.repr_analytic z) (R.repr_zero z hz)
  refine ⟨R.sectionOf F hF,?_,?_⟩
  · intro p w hw
    exact h0 _ (mem_range_self p) w hw
  · apply R.D.base.ext
    intro p
    rw [R.eval,vert,R.value_section hF _ _ p.property,← R.repr_eval]
    exact hf _ p.property

end Slice

end Oka.Grauert.Cut
