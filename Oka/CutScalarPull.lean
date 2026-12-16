module

public import Oka.CutAmbientTopology

/-! Scalar section spaces on arbitrary reduced opens. Pullbacks from smooth spaces are automatically continuous. -/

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
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable {d : ℕ}
open Charts
open scoped Charts


theorem scalar_context (a : Atlas A) : Nonempty (Context A) := by
  let C (U : Opens X) := (ambient a U).some
  let _ : ∀ U, Module ℝ (Coeff A.R U) := fun U => (C U).real
  choose H hc ho using fun U => (C U).frechet
  let _ : ∀ U, TopologicalSpace (Coeff A.R U) := fun U => (H U).t
  exact ⟨⟨fun U => (H U).space,fun U => (C U).ground,fun p r => (C _).ev_ground p r,
    fun _ _ _ => rfl,fun {U} => (C U).eval_cont (hc U) (ho U),
    fun U => (C U).mult_cont (hc U) (ho U),fun U => (H U).convex⟩⟩

variable {Y : Type} [TopologicalSpace Y] {B : Functions Y} {V : Opens Y}

structure Trace (A : Functions X) (U : Opens X) (B : Functions Y) (V : Opens Y) where
  j : U → V
  pull : ∀ b : Coeff B.R V, ∃ a : Coeff A.R U, ∀ p : U, A.ev p a = B.ev (j p) b

namespace Trace
variable (t : Trace A U B V)

def map : Coeff B.R V →+ Coeff A.R U where
  toFun b := (t.pull b).choose
  map_zero' := A.ext fun p => by rw [(t.pull _).choose_spec,map_zero,map_zero]
  map_add' b c := A.ext fun p => by
    rw [(t.pull _).choose_spec,map_add,map_add,(t.pull _).choose_spec,(t.pull _).choose_spec]

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem ev (p : U) (b : Coeff B.R V) : A.ev p (t.map b) = B.ev (t.j p) b :=
  (t.pull b).choose_spec p

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem surj (h : ∀ a : Coeff A.R U, ∃ b : Coeff B.R V, ∀ p : U, B.ev (t.j p) b = A.ev p a) :
    Function.Surjective t.map := by
  intro a
  obtain ⟨b,hb⟩ := h a
  exact ⟨b,A.ext fun p => (t.ev p b).trans (hb p)⟩

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] [Context A]
omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem cont (sm : Smooth B) : (hol sm V).cont (scalars A U) t.map := by
  apply test_cont
  intro _ p
  simp only [t.ev]
  exact hol_cont_ev sm _

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem linear (sm : Smooth B) : (hol sm V).linear (scalars A U) t.map := by
  let _ := (hol sm V).real
  intro r b
  apply A.ext
  intro p
  rw [Context.real,hol_real,t.ev,map_mul,map_mul,Context.value,t.ev,Compact.ev_scalar]

end Trace

end Oka.Grauert.Cut
