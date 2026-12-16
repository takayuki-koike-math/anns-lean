module

public import ANNS.ChapterII.ContinuousCechValues
public import Mathlib.Geometry.Manifold.Sheaf.Smooth
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # ANNS II.3.87. Smooth scalar cochains and evaluation on intersections -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped ContDiff Manifold

namespace ANNS.ChapterII.SmoothExponentialSequence

open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {E : Type*} {X : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X] {ι : Type} {U : ι → Opens X} {n : ℕ}

def smoothValues (E : Type*) (X : TopCat.{0}) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X] : AddLocal X ℂ where
  toLocalPredicate :=
    (contDiffWithinAt_localInvariantProp (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℂ)) ∞).localPredicate X ℂ
  zero_mem _ := contMDiff_const
  add_mem := fun hf hg ↦ ContMDiff.add hf hg
  neg_mem := fun hf ↦ ContMDiff.neg hf

abbrev scalars (E : Type*) (X : TopCat.{0}) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X] := (smoothValues E X).sheaf

def value {D : Opens X} (x : X) (hx : x ∈ D) : S (scalars E X).obj D →+ ℂ where
  toFun s := s.val ⟨x,hx⟩
  map_zero' := rfl
  map_add' _ _ := rfl

open Classical in
def ev (c : A (scalars E X) U n) (t : Fin (n+1) → ι) (x : X) : ℂ :=
  if h : x ∈ meet U t then value x h (c t) else 0

theorem ev_of_mem (c : A (scalars E X) U n) (t : Fin (n+1) → ι) {x : X} (h : x ∈ meet U t) :
    ev c t x = value x h (c t) := dite_eq_left h

theorem ev_smooth (c : A (scalars E X) U n) (t : Fin (n+1) → ι) {x : X} (h : x ∈ meet U t) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (ev c t) x := by
  apply (contMDiffAt_subtype_iff (x := (⟨x,h⟩ : meet U t))).mp
  have e : (fun y : meet U t ↦ ev c t y.val) = (c t).val :=
    funext fun y ↦ ev_of_mem c t y.property
  rw [e]
  exact (c t).property _

theorem ev_diff (c : A (scalars E X) U n) (t : Fin (n+2) → ι) (x : X) (hx : x ∈ meet U t) :
    ev (d (scalars E X) U n c) t x =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • ev c (t ∘ i.succAbove) x := by
  rw [ev_of_mem _ _ hx,coboundary_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul,ev_of_mem _ _ (meet_le U i.succAbove t hx)]
  rfl

end ANNS.ChapterII.SmoothExponentialSequence
