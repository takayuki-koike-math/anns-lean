module

public import Oka.CoordinatePatches
public import Oka.AnalyticEvaluation
public import Oka.EmbeddedStein
public import Oka.GenericFunctions

/-! Compatible bounded ambient lifts form a completely metrizable space.
The lifts are part of the parameters, so no uniqueness in normal directions is needed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {d : ℕ}

namespace Cover
variable (C : Cover A d)


instance : Countable C.T := C.countable

abbrev Family := ∀ i, (C.P i).Hinf

def compatible : Submodule ℂ C.Family where
  carrier := {a | ∀ (x : X) (i j : C.T) (hi : x ∈ (C.P i).U) (hj : x ∈ (C.P j).U),
    (a i).val ((C.P i).z x hi) = (a j).val ((C.P j).z x hj)}
  zero_mem' := fun _ _ _ _ _ => rfl
  add_mem' := fun ha hb x i j hi hj => congrArg₂ (· + ·) (ha x i j hi hj) (hb x i j hi hj)
  smul_mem' := fun c _ ha x i j hi hj => congrArg (c • ·) (ha x i j hi hj)

abbrev B := ↥C.compatible

theorem closed : IsClosed (C.compatible : Set C.Family) := by
  change IsClosed {a : C.Family | ∀ (x : X) (i j : C.T) (hi : x ∈ (C.P i).U)
      (hj : x ∈ (C.P j).U), (a i).val ((C.P i).z x hi) = (a j).val ((C.P j).z x hj)}
  simp only [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq
      ((BoundedHolomorphic.cont_eval _).comp (continuous_apply i))
      ((BoundedHolomorphic.cont_eval _).comp (continuous_apply j))

instance metrizable : IsCompletelyMetrizableSpace C.B := C.closed.isCompletelyMetrizableSpace

def Represents (a : C.Family) (s : A.Global) :=
  ∀ i x, x ∈ (C.P i).U → (a i).function ((C.P i).f x) = A.val s x

theorem compat {a : C.Family} {s : A.Global} (h : C.Represents a s) : a ∈ C.compatible := by
  intro x i j hi hj
  rw [← BoundedHolomorphic.function_apply,← BoundedHolomorphic.function_apply]
  exact (h i x hi).trans (h j x hj).symm

theorem lift (s : A.Global) : ∃ a : C.B, C.Represents a.val s := by
  choose a ha using fun i => (C.P i).lift s
  exact ⟨⟨a,C.compat ha⟩,ha⟩

theorem realize (H : IsStein A) (a : C.B) : ∃ s : A.Global, C.Represents a.val s := by
  choose i hi using C.cover
  let v := fun x => (a.val (i x)).val ((C.P (i x)).z x (hi x))
  have hv (j : C.T) (x : X) (hx : x ∈ (C.P j).U) :
      v x = (a.val j).function ((C.P j).f x) :=
    (a.property x (i x) j (hi x) hx).trans
      ((a.val j).function_apply ((C.P j).z _ hx)).symm
  obtain ⟨s,hs⟩ := A.glue (U := ⊤) (f := v) (by
    intro x _
    let P := C.P (i x)
    obtain ⟨t,ht⟩ := H.calculus P.s P.U (a.val (i x)).function
      (fun y hy => (a.val _).analytic _ (P.inside y hy))
    exact ⟨_,le_top,hi x,t,fun y => (ht y).trans (hv (i x) _ y.property).symm⟩)
  exact ⟨s,fun j x hx => (hv j x hx).symm.trans (hs ⟨x,trivial⟩).symm⟩

theorem axis (i : C.T) (k : (C.P i).I) :
    ∃ a : C.B, ∀ z ∈ (C.P i).G, (a.val i).function z = z k := by
  obtain ⟨a,ha⟩ := C.lift ((C.P i).s k)
  obtain ⟨g,hg⟩ := (C.P i).axis k
  let b : C.Family := Function.update a.val i g
  have hb : C.Represents b ((C.P i).s k) := by
    intro j x hx
    by_cases h : j = i
    · subst j
      rw [show b i = g from Function.update_self ..]
      exact hg _ ((C.P i).inside x hx)
    · rw [show b j = a.val j from Function.update_of_ne h ..]
      exact ha j x hx
  refine ⟨⟨b,C.compat hb⟩,?_⟩
  change ∀ z ∈ (C.P i).G, (b i).function z = z k
  rw [show b i = g from Function.update_self ..]
  exact hg

theorem continuous_entry (i : C.T) : Continuous (fun a : C.B => a.val i) :=
  (continuous_apply i).comp continuous_subtypeVal

end Cover

end Oka.Stein
