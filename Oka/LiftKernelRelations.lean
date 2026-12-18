module

public import Oka.LiftKernelCancel

/-! Lifting relations through successive cuts. At the initial term regularity on the cochains suffices. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R : Type} [CommRing R] {I J K L : Type}
variable {C E : Cochains R} {j : ℕ} {P : Ideal R} {t : R}
variable {A : (I → R) →ₗ[R] (J → R)} {B : (J → R) →ₗ[R] (K → R)}

def KernelLift (P : Ideal R) (A : (I → R) →ₗ[R] (J → R)) : Prop :=
  ∀ x, Inside P (A x) → ∃ y, A y = 0 ∧ Inside P (x-y)

theorem KernelLift.bottom (A : (I → R) →ₗ[R] (J → R)) : KernelLift ⊥ A :=
  fun x h => ⟨x,Inside.bottom.mp h,Inside.bottom.mpr (sub_self x)⟩

theorem KernelLift.snoc (h : KernelLift P A) (e : Saturated P A t) :
    KernelLift (P ⊔ Ideal.span {t}) A := by
  intro x hx
  obtain ⟨v,hv⟩ := hx.split
  have h₀ := hv.neg
  rw [neg_sub] at h₀
  obtain ⟨w,hw⟩ := e v ⟨x,h₀⟩
  have hz : Inside P (A (x - t • w)) := by
    rw [map_sub,map_smul,← sub_add_sub_cancel (A x) (t • v),← smul_sub]
    exact hv.add (fun i => P.mul_mem_left t (hw i))
  obtain ⟨y,hy,he⟩ := h _ hz
  refine ⟨y,hy,?_⟩
  rw [show x-y = (x - t • w - y) + t • w by abel]
  exact (he.mono le_sup_left).add
    ((Inside.multiple (Ideal.subset_span (Set.mem_singleton t)) w).mono le_sup_right)

theorem Reduces.initial {P : Ideal R} (r : Reduces C ⊥ E P)
    (s : Presents C 0 ⊥ A B) : KernelLift P A := by
  induction r with
  | refl => exact .bottom A
  | snoc r a ih =>
    exact ih.snoc (((s.transfer r).cancels a.base).mp (Cancels.initial (a.regular 1)))

def InitialLaw (C : Cochains R) (P : Ideal R) : Prop :=
  ∀ {I J K : Type} {A : (I → R) →ₗ[R] (J → R)} {B : (J → R) →ₗ[R] (K → R)},
    Presents C 0 ⊥ A B → KernelLift P A
end Oka.Grauert.Perfect
