module

public import Oka.CutLocalDimension
public import Oka.CutEvaluation

/-! Countably many ambient spaces suffice to represent sections on an arbitrary open of a reduced space. -/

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
open scoped Entire Charts


structure Ambient (A : Functions X) (U : Opens X) where
  B : Type
  count : Countable B
  W : B → Opens X
  i : ∀ r, W r ≤ U
  cover : ∀ x ∈ U, ∃ r, x ∈ W r
  D : ∀ r, Place A (W r)

attribute [instance] Ambient.count

theorem ambient (a : Atlas A) (U : Opens X) : Nonempty (Ambient A U) := by
  choose W hw h D using fun p : U => place_near a p.val p.property
  obtain ⟨s,c,e⟩ := isOpen_iUnion_countable (fun p => (W p : Set X)) (fun p => (W p).isOpen)
  refine ⟨⟨s,c.to_subtype,fun r => W r,fun r => hw r,?_,fun r => (D r).some⟩⟩
  intro x hx
  have h' : x ∈ ⋃ p ∈ s, (W p : Set X) := by rw [e]; exact mem_iUnion.mpr ⟨⟨x,hx⟩,h _⟩
  obtain ⟨p,hp,hx'⟩ := mem_iUnion₂.mp h'
  exact ⟨⟨p,hp⟩,hx'⟩

namespace Ambient
variable (C : Ambient A U)
abbrev E := ∀ r, Entire.E (C.D r).V
abbrev atPoint (r : C.B) (x : C.W r) := (Entire.algebra (C.D r).V).ev (Entire.point ((C.D r).j x))

def matchesAt (z : C.E) (a : Coeff A.R U) :=
  ∀ r (x : C.W r), C.atPoint r x (z r) = A.ev (Opens.inclusion (C.i r) x) a

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem unique {z : C.E} {a b : Coeff A.R U} (ha : C.matchesAt z a) (hb : C.matchesAt z b) :
    a = b := by
  apply A.ext
  intro x
  obtain ⟨r,hr⟩ := C.cover x x.property
  exact (ha r ⟨x,hr⟩).symm.trans (hb r ⟨x,hr⟩)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem exists_rep (a : Coeff A.R U) : ∃ z, C.matchesAt z a := by
  choose z hz using fun r => (C.D r).ext (ρ A.R (C.i r) a)
  exact ⟨z,fun r x => (hz r x).trans (A.res _ _ _)⟩

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem glue (z : C.E)
    (h : ∀ r t (x : X) (hr : x ∈ C.W r) (ht : x ∈ C.W t),
      C.atPoint r ⟨x,hr⟩ (z r) = C.atPoint t ⟨x,ht⟩ (z t)) :
    ∃ a, C.matchesAt z a := by
  choose r hr using fun x : U => C.cover x x.property
  let f (x : X) := if hx : x ∈ U then C.atPoint (r ⟨x,hx⟩) ⟨x,hr _⟩ (z (r ⟨x,hx⟩)) else 0
  have eq (b : C.B) (x : C.W b) : f x = C.atPoint b x (z b) := by
    unfold f
    rw [dite_eq_left (C.i b x.property)]
    exact h _ _ _ _ _
  suffices ∃ a : Coeff A.R U, ∀ y : U, A.ev y a = f y by
    obtain ⟨a,ha⟩ := this
    exact ⟨a,fun b x => (eq b x).symm.trans (ha (Opens.inclusion (C.i b) x)).symm⟩
  apply A.glue
  intro x hx
  obtain ⟨b,hb⟩ := C.cover x hx
  obtain ⟨a,ha⟩ := (C.D b).pull le_rfl (Entire.val (z b)) (fun _ => Entire.analytic _ _)
  exact ⟨_,C.i b,hb,a,fun y => (ha y).trans (eq b y).symm⟩

end Ambient

end Oka.Grauert.Cut
