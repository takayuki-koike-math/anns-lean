module

public import ANNS.ChapterIII.SamuelLexicalMinimum

/-! # ANNS III.2.71–72. Transport of jet coordinates by local isomorphisms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2280000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}

variable [IsLocalRing A] [IsLocalRing B] {e : A ≃+* B}

theorem value_map (c : Coeff α) (d : Coeff β) (g : A →+* B)
    (p : ∀ z, g (α z) = β z) (h : ∀ x ∈ maximalIdeal A, g x ∈ maximalIdeal B) (a : A) :
    value d (g a) = value c a := by
  apply (value_eq _ _ _).mpr
  rw [← p,← map_sub]
  exact h _ ((value_eq _ _ _).mp rfl)

theorem map_maximal (e : A ≃+* B) (h : a ∈ maximalIdeal A) : e a ∈ maximalIdeal B := by
  rw [← map_maximalIdeal_of_surjective e.toRingHom e.surjective]
  exact Ideal.mem_map_of_mem e.toRingHom h

namespace Axes

variable [Fintype ι]
variable (u : Axes β ι)

def pull (e : A ≃+* B) (p : ∀ z, e (α z) = β z) : Axes α ι where
  toFrame := u.toFrame.pull e p (map_maximalIdeal_of_surjective e.toRingHom e.surjective)
  coeff := by
    intro a
    obtain ⟨z,h⟩ := u.coeff (e a)
    rw [← p,← map_sub] at h
    exact ⟨z,by simpa only [RingEquiv.symm_apply_apply] using map_maximal e.symm h⟩

variable [IsNoetherianRing A] [IsNoetherianRing B]

theorem pull_op (p : ∀ z, e (α z) = β z) (s : Multiset ι) (a : A) :
    e ((u.pull e p).op s a) = u.op s (e a) := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons i s ih =>
    rw [step,step]
    exact (FieldDer.pull_apply _ e p _).trans (congrArg (u.dir i) ih)

theorem pull_entry (p : ∀ z, e (α z) = β z) (s : Multiset ι) (a : A) :
    (u.pull e p).entry s a = u.entry s (e a) := by
  rw [entry,entry,← value_map _ u.coeff e.toRingHom p (fun _ => map_maximal e)]
  exact congrArg _ (u.pull_op p s a)

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
