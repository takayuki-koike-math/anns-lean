module

public import Oka.Family

/-! # ANNS III.1.18 (i). Coordinate lines in complex affine space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace ANNS.ChapterIII.Hartogs

open Filter Set Metric
open scoped Topology NNReal Classical

variable {n : ℕ}

/-- Holomorphic on each coordinate line, with no continuity assumption on the
joint function. We use increments (the parameter of differentiation is 0). -/
def Separate {ι : Type} [DecidableEq ι] (D : Set (ι → ℂ)) (f : (ι → ℂ) → ℂ) : Prop :=
  ∀ x ∈ D, ∀ i : ι, DifferentiableAt ℂ (fun t : ℂ ↦ f (x + Pi.single i t)) 0

def assemble (n : ℕ) : ((Fin n → ℂ) × ℂ) ≃L[ℂ] (Fin (n+1) → ℂ) :=
  let L : ((Fin n → ℂ) × ℂ) ≃ₗ[ℂ] (Fin (n+1) → ℂ) := {
    toEquiv := (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ ↦ ℂ))
    map_add' := by
      intro x y
      ext i
      cases i using Fin.cases <;> simp
    map_smul' := by
      intro c x
      ext i
      cases i using Fin.cases <;> simp }
  L.toContinuousLinearEquiv

@[simp] theorem assemble_zero (z : Fin n → ℂ) (w : ℂ) :
    assemble n (z,w) 0 = w := Fin.cons_zero (α := fun _ : Fin (n+1) ↦ ℂ) w z

@[simp] theorem assemble_succ (z : Fin n → ℂ) (w : ℂ) (i : Fin n) :
    assemble n (z,w) i.succ = z i := Fin.cons_succ (α := fun _ : Fin (n+1) ↦ ℂ) w z i

theorem assemble_head (z : Fin n → ℂ) (w t : ℂ) :
    assemble n (z,w+t) = assemble n (z,w) + Pi.single 0 t := by
  funext i
  cases i using Fin.cases <;> simp 

theorem assemble_tail (z : Fin n → ℂ) (w t : ℂ) (j : Fin n) :
    assemble n (z + Pi.single j t,w) = assemble n (z,w) + Pi.single j.succ t := by
  funext i
  cases i using Fin.cases <;> simp [Pi.single_apply]

theorem Separate.tail {D : Set (Fin (n+1) → ℂ)} {f : (Fin (n+1) → ℂ) → ℂ}
    (h : Separate D f) (w : ℂ) :
    Separate {z | assemble n (z,w) ∈ D} (fun z ↦ f (assemble n (z,w))) := by
  intro x hx i
  simpa only [assemble_tail] using h (assemble n (x,w)) hx i.succ

theorem Separate.head {D : Set (Fin (n+1) → ℂ)} {f : (Fin (n+1) → ℂ) → ℂ}
    (h : Separate D f) {p : (Fin n → ℂ) × ℂ} (hp : assemble n p ∈ D) :
    DifferentiableAt ℂ (fun w ↦ f (assemble n (p.1,w))) p.2 := by
  have hs : DifferentiableAt ℂ (fun t : ℂ ↦ f (assemble n (p.1,p.2+t))) 0 := by
    simpa only [assemble_head] using h (assemble n (p.1,p.2)) hp 0
  have hf : DifferentiableAt ℂ (fun t : ℂ ↦ f (assemble n (p.1,p.2+t))) (p.2-p.2) :=
    (sub_self p.2).symm ▸ hs
  simpa [Function.comp_def] using hf.comp p.2 (f := fun w ↦ w-p.2)
    (differentiableAt_id.sub_const _)

end ANNS.ChapterIII.Hartogs
