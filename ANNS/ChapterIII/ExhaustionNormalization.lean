module

public import ANNS.ChapterIII.ExhaustionSmallChange

/-! # ANNS III.2.185. Normalizing a smooth strict exhaustion on a finite set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1930000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

open Set Filter ComplexTangent Plurisubharmonic Plurisubharmonic.Space
open scoped Topology ContDiff
variable {X : Type} [TopologicalSpace X] {A : Oka.Stein.Functions X}
variable {x : X} {U W : Opens X} {L : Set X}
variable {f g : X → ℝ}
open Strict

/-- Normalize without assuming a global embedding, and without any
    nonsingularity condition on the points of the finite set. -/
theorem finite_normalization [T2Space X] (k : L.Finite) (e : Exhausts f)
    (u : ∀ x, PositiveAt A f x) :
    ∃ g : X → ℝ, Exhausts g ∧ (∀ x, PositiveAt A g x) ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x, g x = 0 ↔ x ∈ L) ∧ ∀ x ∈ L, QuadraticAt A g x := by
  obtain ⟨v,b,p,l⟩ := prepare e u
  let := k.to_subtype
  obtain ⟨N,h,m⟩ := k.t2_separation
  let B (i : L) : Opens X := ⟨N i.val,(h i.val).2⟩
  choose W K g j a using fun i : L => small_change (p i.val) l
    (show i.val ∈ B i from (h i.val).1)
  have d (i w : L) (x : X) (t : x ∈ W i) (s : x ∈ W w) : i = w :=
    Subtype.ext (m.elim_set i.property w.property x (j i t) (j w s))
  let G (x : X) := if t : ∃ i, x ∈ W i then g t.choose x else v x
  have t (i : L) (x : X) (hx : x ∈ W i) : G x = g i x := by
    let q : ∃ i, x ∈ W i := ⟨i,hx⟩
    dsimp only [G]
    rw [dite_eq_left q,← d i _ x hx q.choose_spec]
  have n (i : L) (x : X) (hx : x ∈ W i) : G =ᶠ[𝓝 x] g i :=
    Filter.eventuallyEq_of_mem ((W i).isOpen.mem_nhds hx) (fun y hy => t i y hy)
  have c : IsCompact (⋃ i, K i) := isCompact_iUnion fun i => (a i).compact
  have o (x) (hx : x ∉ ⋃ i, K i) : G x = v x := by
    by_cases y : ∃ i, x ∈ W i
    · obtain ⟨i,r⟩ := y
      exact (t i x r).trans ((a i).agrees x r (fun z => hx (mem_iUnion.mpr ⟨i,z⟩)))
    exact dite_eq_right y
  have r (x) : PositiveAt A G x := by
    by_cases y : ∃ i, x ∈ W i
    · obtain ⟨i,hx⟩ := y
      exact ((a i).positive x hx).congr (n i x hx).symm
    have w : x ∈ (⋃ i, K i)ᶜ := by
      intro w
      obtain ⟨i,s⟩ := mem_iUnion.mp w
      exact y ⟨i,(a i).contained s⟩
    exact (p x).congr (Filter.eventuallyEq_of_mem
      (c.isClosed.isOpen_compl.mem_nhds w) (fun z hz => (o z hz).symm))
  refine ⟨G,unchanged_outside (continuous p) (continuous r) b c o,r,?_,?_,?_⟩
  · intro x
    by_cases y : ∃ i, x ∈ W i
    · obtain ⟨i,hx⟩ := y
      rw [t i x hx]
      exact (a i).nonneg x hx
    rw [show G x = v x from dite_eq_right y]
    exact le_trans (by norm_num) (l x)
  · intro x
    constructor
    · intro z
      by_cases y : ∃ i, x ∈ W i
      · obtain ⟨i,hx⟩ := y
        rw [t i x hx,(a i).zero x hx] at z
        exact z.symm ▸ i.property
      rw [show G x = v x from dite_eq_right y] at z
      exact False.elim ((lt_of_lt_of_le (by norm_num : (0:ℝ) < 5) (l x)).ne' z)
    intro hx
    let i : L := ⟨x,hx⟩
    exact (t i x (a i).mem).trans (((a i).zero x (a i).mem).mpr rfl)
  · intro x hx
    let i : L := ⟨x,hx⟩
    obtain ⟨z,w⟩ := (a i).quadratic
    exact ⟨z,(n i x (a i).mem).trans w⟩

open ANNS.ChapterII.Ringed Potentials

theorem normalized_complete {R : LocRingSpC} {h : IsComplexSpace R}
    (u : StronglyOneComplete h) {D : Set R.space} (d : D.Finite) :
    ∃ g : R.space → ℝ, Normalized h D g ∧
      CkStrictOn (base h) 2 g univ ∧ ∀ x ∈ D, QuadraticAt (base h) g x := by
  let := h.hausdorff
  obtain ⟨f,s,e,b⟩ := u
  obtain ⟨g,v,w,n,z,q⟩ := finite_normalization d e
    (show ∀ x, PositiveAt (base h) f x from fun x => ⟨s x trivial,b x trivial⟩)
  exact ⟨g,⟨fun x _ => (w x).smooth,fun x _ => (CkStrictAt.split (w x).strict).2.2,
    fun x _ => (w x).strict,v,n,z⟩,fun x _ => (w x).strict,q⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion
