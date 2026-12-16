module

public import ANNS.ChapterII.CechGlobalComparison
public import ANNS.ChapterII.AdditiveLocalFunctions
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Analysis.Complex.Basic

/-! # ANNS II.3.86. Continuous scalar cochains and evaluation on open intersections -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

namespace ExponentialSequence

open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

variable {X : TopCat.{0}} {ι : Type} {U : ι → Opens X} {n : ℕ}

def continuousValues (X : TopCat.{0}) (B : Type) [AddCommGroup B] [TopologicalSpace B]
    [IsTopologicalAddGroup B] : AddLocal X B where
  toLocalPredicate := TopCat.continuousLocal X B
  zero_mem _ := continuous_const
  add_mem := fun hf hg ↦ Continuous.add hf hg
  neg_mem := fun hf ↦ Continuous.neg hf

abbrev scalars (X : TopCat.{0}) := (continuousValues X ℂ).sheaf

def value {D : Opens X} (x : X) (hx : x ∈ D) : S (scalars X).obj D →+ ℂ where
  toFun s := s.val ⟨x,hx⟩
  map_zero' := rfl
  map_add' _ _ := rfl

open Classical in
def ev (c : A (scalars X) U n) (t : Fin (n+1) → ι) (x : X) : ℂ :=
  if h : x ∈ meet U t then value x h (c t) else 0

theorem ev_of_mem (c : A (scalars X) U n) (t : Fin (n+1) → ι) {x : X} (h : x ∈ meet U t) :
    ev c t x = value x h (c t) := dite_eq_left h

theorem ev_continuous (c : A (scalars X) U n) (t : Fin (n+1) → ι) {x : X} (h : x ∈ meet U t) :
    ContinuousAt (ev c t) x := by
  apply ContinuousOn.continuousAt _ ((meet U t).isOpen.mem_nhds h)
  rw [continuousOn_iff_continuous_domRestrict]
  have e : Set.domRestrict (meet U t : Set X) (ev c t) = (c t).val :=
    funext fun y ↦ ev_of_mem c t y.property
  rw [e]
  exact (c t).property

theorem ev_diff (c : A (scalars X) U n) (t : Fin (n+2) → ι) (x : X) (hx : x ∈ meet U t) :
    ev (d (scalars X) U n c) t x =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • ev c (t ∘ i.succAbove) x := by
  rw [ev_of_mem _ _ hx,coboundary_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul,ev_of_mem _ _ (meet_le U i.succAbove t hx)]
  rfl

theorem cons_mem (t : Fin (n+1) → ι) {x : X} (hx : x ∈ meet U t) {j : ι} (hj : x ∈ U j) :
    x ∈ meet U (Fin.cons j t) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using hj
  | succ i => simpa only [Fin.cons_succ] using hx i

end ExponentialSequence

end ANNS.ChapterII
