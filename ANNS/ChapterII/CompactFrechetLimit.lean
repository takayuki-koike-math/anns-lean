module

public import ANNS.ChapterII.CompactFrechetComparison
public import Mathlib.Algebra.Colimit.Module

/-! # II.3.118. A countable limit with the final locally convex topology

All continuous seminorms on the stages are tested. Injectivity of the
transition maps and separation of the quotient cohomology are not needed.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech

universe u

variable {X : TopCat.{u}} {ι κ : Type u} {n : ℕ}
open ANNS.NonnegativeCohomology


namespace Sequence

variable {Z : Set X} {F : AbSheaf X} [SectionSpaces F]
    (P : ℕ → Along.Stage Z F) (h : ∀ m, Along.Smaller (P (m+1)) (P m)) (n : ℕ)

abbrev term (m : ℕ) := Q F (P m).family n

omit [SectionSpaces F] in
include h in
theorem exists_refinement (i j : ℕ) (hij : i ≤ j) :
    Nonempty (Refinement (P i).family (P j).family) := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨.refl _⟩
  | succ j _ ih => exact ⟨ih.some.comp (h j).2.2.choose⟩

def transition (i j : ℕ) (hij : i ≤ j) : term P n i →ₗ[ℂ] term P n j :=
  (pullQ F (exists_refinement P h i j hij).some n).toLinearMap

theorem transition_continuous (i j : ℕ) (hij : i ≤ j) :
    Continuous (transition P h n i j hij) :=
  (pullQ F (exists_refinement P h i j hij).some n).continuous

theorem transition_id (i : ℕ) (x : term P n i) : transition P h n i i le_rfl x = x := by
  apply (cechEquiv F (P i).family n).injective
  exact (cechEquiv_pull F _ _ _).trans (by
    rw [independent F.obj _ (Refinement.refl _),onH_id]
    rfl)

theorem transition_comp (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (x : term P n i) :
    transition P h n j k hjk (transition P h n i j hij x) =
      transition P h n i k (hij.trans hjk) x := by
  let r := (exists_refinement P h i j hij).some
  let s := (exists_refinement P h j k hjk).some
  exact DFunLike.congr_fun ((pullQ_comp F r s n).trans (pullQ_independent F _
    (exists_refinement P h i k (hij.trans hjk)).some n)) x

def Limit := Module.DirectLimit (term P n) (transition P h n)

instance : AddCommGroup (Limit P h n) :=
  inferInstanceAs (AddCommGroup (Module.DirectLimit (term P n) (transition P h n)))

instance : Module ℂ (Limit P h n) :=
  inferInstanceAs (Module ℂ (Module.DirectLimit (term P n) (transition P h n)))

def leg (m : ℕ) : term P n m →ₗ[ℂ] Limit P h n :=
  Module.DirectLimit.of ℂ ℕ (term P n) (transition P h n) m

theorem leg_transition (i j : ℕ) (hij : i ≤ j) (x : term P n i) :
    leg P h n j (transition P h n i j hij x) = leg P h n i x :=
  Module.DirectLimit.of_f

theorem exists_rep (x : Limit P h n) : ∃ i y, leg P h n i y = x :=
  Module.DirectLimit.exists_of (G := term P n) (f := transition P h n) x

def seminorms : {p : Seminorm ℂ (Limit P h n) // ∀ m, Continuous (p.comp (leg P h n m))}
    → Seminorm ℂ (Limit P h n) := Subtype.val

instance : TopologicalSpace (Limit P h n) :=
  (SeminormFamily.moduleFilterBasis (seminorms P h n)).topology

theorem defines : WithSeminorms (seminorms P h n) := ⟨rfl⟩

instance : IsTopologicalAddGroup (Limit P h n) := (defines P h n).isTopologicalAddGroup
instance : PolynormableSpace ℂ (Limit P h n) := (defines P h n).toPolynormableSpace

theorem continuous_leg (m : ℕ) : Continuous (leg P h n m) :=
  (defines P h n).continuous_of_continuous_comp _ (fun p ↦ p.property m)

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [PolynormableSpace ℂ E]

theorem final_topology (f : Limit P h n →ₗ[ℂ] E) :
    Continuous f ↔ ∀ i, Continuous (f.comp (leg P h n i)) := by
  refine ⟨fun hf i ↦ hf.comp (continuous_leg P h n i),fun hf ↦ ?_⟩
  let q := PolynormableSpace.withSeminorms ℂ E
  apply q.continuous_of_continuous_comp
  intro p
  exact (defines P h n).continuous_seminorm
    ⟨p.val.comp f,fun i ↦ (q.continuous_seminorm p).comp (hf i)⟩

end Sequence

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech
