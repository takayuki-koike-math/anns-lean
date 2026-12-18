module

public import Oka.MatrixCutSplit
public import Oka.FiniteCoverSequence

/-! Cancellation in the successive cokernels is equivalent to the kernel-lifting test at the closed point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open RingTheory.Sequence IsLocalRing
variable {R : Type} [CommRing R] {I J K L : Type}
variable {C E : Cochains R} {j : ℕ} {P : Ideal R} {t : R}
variable {A : (I → R) →ₗ[R] (J → R)} {B : (J → R) →ₗ[R] (K → R)}
variable {l : List R}

def Stages (A : (I → R) →ₗ[R] (J → R)) : Ideal R → List R → Prop
  | _, [] => True
  | P, t :: s => Saturated P A t ∧ Stages A (P ⊔ Ideal.span {t}) s

theorem Stages.lifts {m : List R} (s : Stages A (Ideal.ofList m) l)
    (h : KernelLift (Ideal.ofList m) A) : KernelLift (Ideal.ofList (m ++ l)) A := by
  induction l generalizing m with
  | nil => simpa only [List.append_nil] using h
  | cons t l ih =>
    rw [Stages] at s
    have e : Ideal.ofList (m ++ [t]) = Ideal.ofList m ⊔ Ideal.span {t} := by
      rw [Ideal.ofList_append,Ideal.ofList_singleton]
    have k := h.snoc s.1
    have r := s.2
    rw [← e] at k r
    rw [show m ++ t::l = m ++ [t] ++ l by simp]
    exact ih r k

theorem Split.stages [Finite J] (a : Split A) (m : List R)
    (h : IsWeaklyRegular R (m ++ l)) : Stages A (Ideal.ofList m) l := by
  induction l generalizing m with
  | nil => trivial
  | cons t l ih =>
    rw [Stages]
    refine ⟨a.saturated (cancel_prefix m t l h),?_⟩
    have e : Ideal.ofList (m ++ [t]) = Ideal.ofList m ⊔ Ideal.span {t} := by
      rw [Ideal.ofList_append,Ideal.ofList_singleton]
    rw [← e]
    apply ih
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h

theorem stages_iff [Finite I] [Finite J] [IsLocalRing R]
    (h : IsWeaklyRegular R l) (e : Ideal.ofList l = maximalIdeal R) :
    Stages A ⊥ l ↔ KernelLift (maximalIdeal R) A := by
  constructor
  · intro t
    have r := Stages.lifts (m := []) (A := A) (l := l)
      (by rw [Ideal.ofList_nil]; exact t) (by rw [Ideal.ofList_nil]; exact KernelLift.bottom _)
    rwa [List.nil_append,e] at r
  · intro t
    simpa only [Ideal.ofList_nil] using (split_iff_lift.mpr t).stages (l := l) [] h
end Oka.Grauert.Perfect
