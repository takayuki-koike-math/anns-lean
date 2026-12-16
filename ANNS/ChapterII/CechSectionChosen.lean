module

public import ANNS.ChapterII.CechSectionInitial
public import ANNS.ChapterII.CompactFrechetTransport

/-! # ANNS II.3.118. Pass from the prescribed intersections to the actual complexes and the LF criterion. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.OnOpens

open Topology
open scoped Classical
universe u
variable {X : TopCat.{u}} {ι κ : Type u} {Z : Set X} {F : AbSheaf X} {L : Opens X → Prop}
variable (p : OnOpens F L) {D E : Opens X}


variable (v : Scalars F)

def FrechetOn : Prop :=
  ∀ U (h : L U), @Frechet (S F.obj U) _ (v.modC U) (p.unif U h)

theorem on_chosen (d : L D) :
    (p.extend v).unif D = p.unif D d :=
  p.initial_eq d

theorem intersections (hf : p.FrechetOn v) (U : ι → Opens X)
    (hu : ∀ n (t : Fin (n+1) → ι), L (meet U t)) :
    letI := p.extend v
    FrechetIntersections F U := by
  intro n t
  change @Frechet (S F.obj (meet U t)) _ (v.modC _) (p.initial _)
  rw [p.initial_eq (hu n t)]
  exact hf _ _

open Sequence

variable (P : ℕ → Along.Stage Z F)

def Used (U : Opens X) : Prop :=
  ∃ (m n : ℕ) (t : Fin (n+1) → (P m).index), meet (P m).family t = U

variable (a : OnOpens F (Used P)) (ha : a.FrechetOn v)

include ha in
theorem stages (m : ℕ) :
    letI := a.extend v
    FrechetIntersections F (P m).family :=
  a.intersections v ha _ (fun n t ↦ ⟨m,n,t,rfl⟩)

include ha in
theorem stage_cochains (m q : ℕ) :
    letI := a.extend v
    Frechet (A F (P m).family q) := by
  have := (P m).finite
  let := a.extend v
  exact cochains F _ (stages v P a ha m) q

variable (h : ∀ m, Along.Smaller (P (m+1)) (P m)) (q : ℕ)
    [Trace.PointSeparated Z] (hZ : IsCompact Z) (hc : Along.CoverCofinal P)

def strict_limit (ha : a.FrechetOn v) :
    letI := a.extend v
    (∀ m, T2Space (term P q m)) → Strict P h q →
      StrictPresentation (Center P h q hZ hc) :=
  letI := a.extend v
  center_strict_LF P h q hZ hc (stages v P a ha)

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.OnOpens
