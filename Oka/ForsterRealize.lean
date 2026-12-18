module

public import Oka.ForsterCompatible

/-! Gluing compatible lifts into a global section and prescribing an arbitrary chosen lift on one chart. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

namespace FrameCover
variable (C : FrameCover M n d)

def Represents (a : C.Family) (s : Sec M ⊤) : Prop :=
  ∀ (i : C.T) (x : X) (h : x ∈ (C.F i).U), (C.F i).value h (a i) = atGerm s x

theorem compat {a : C.Family} {s : Sec M ⊤} (h : C.Represents a s) : a ∈ C.compatible :=
  fun x i j hi hj => (h i x hi).trans (h j x hj).symm

theorem lift (s : Sec M ⊤) : ∃ a : C.Parameters, C.Represents a.val s := by
  choose a h using fun i => C.lifts i s
  have e : C.Represents a s := fun i _ t => h i t
  exact ⟨⟨a,C.compat e⟩,e⟩

theorem realize (a : C.Parameters) : ∃ s : Sec M ⊤, C.Represents a.val s := by
  choose i hi using C.cover
  let v (y : X) := (C.F (i y)).value (hi y) (a.val (i y))
  have e (j : C.T) (y : X) (h : y ∈ (C.F j).U) :
      (C.F j).value h (a.val j) = v y := a.property y j (i y) h (hi y)
  obtain ⟨s,hs,_⟩ := Restriction.glue X.scalars (U := ⊤) (fun y => v y.val) (by
    intro y
    exact ⟨(C.F (i y.val)).U,le_top,hi y.val,
      (C.F (i y.val)).sectionOf (a.val (i y.val)),fun z => e _ _ z.property⟩)
  exact ⟨s,fun j y h => (e j y h).trans (hs ⟨y,trivial⟩).symm⟩

theorem prescribe (i : C.T) (s : Sec M ⊤) (u : (C.F i).Row)
    (e : ∀ (y : X) (h : y ∈ (C.F i).U), (C.F i).value h u = atGerm s y) :
    ∃ a : C.Parameters, a.val i = u := by
  obtain ⟨a,ha⟩ := C.lift s
  let b : C.Family := Function.update a.val i u
  have hb : C.Represents b s := by
    intro j y h
    by_cases k : j = i
    · subst j
      rw [show b i = u from Function.update_self ..]
      exact e y h
    · rw [show b j = a.val j from Function.update_of_ne k ..]
      exact ha j y h
  exact ⟨⟨b,C.compat hb⟩,Function.update_self ..⟩

end FrameCover
end Oka.Grauert.Forster
