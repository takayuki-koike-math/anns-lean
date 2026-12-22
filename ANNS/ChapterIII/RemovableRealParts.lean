module

public import ANNS.ChapterIII.RemovePluripolar

/-! # ANNS III.2.94. Extending the two signs and recovering a finite real-valued pluriharmonic function. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}
namespace Atlas

open ANNS.ChapterIII.Pluriharmonic
open scoped ComplexConjugate

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart X} {b : Chart Y}
  {x : X} {f g : X → ℂ} {h : Y → ℂ} {U V : Set X}

open Plurisubharmonic Metric

variable {u w : X → WithBot ℝ} {v : Y → WithBot ℝ} {d : Chart X} {r : X → ℝ}

open MeasureTheory

variable {E L T : Set X} {φ ψ : X → WithBot ℝ}

open Plurisubharmonic.Envelope

namespace Removal

variable {C b : ℝ}

def BoundedNear {Y : Type} [Norm Y] (E : Set X) (f : X → Y) : Prop :=
  ∀ x ∈ E, ∃ C : ℝ, ∀ᶠ z in 𝓝[Eᶜ] x, ‖f z‖ ≤ C

theorem BoundedNear.mono {Y Z : Type} [Norm Y] [Norm Z] {v : X → Y} {w : X → Z}
    (h : BoundedNear E v) (he : ∀ x, ‖w x‖ ≤ ‖v x‖) : BoundedNear E w := by
  intro x hx
  obtain ⟨C,hC⟩ := h x hx
  exact ⟨C,hC.mono fun _ hy ↦ (he _).trans hy⟩

theorem BoundedNear.above (h : BoundedNear E r) :
    BoundedAboveNear E (Plane.ofReal r) := by
  intro x hx
  obtain ⟨C,hC⟩ := h x hx
  exact ⟨C,hC.mono fun y hy ↦ WithBot.coe_le_coe.mpr ((le_abs_self _).trans hy)⟩

theorem signs_zero {p q : WithBot ℝ} (h : p + q = 0) :
    ∃ t : ℝ, p = ↑t ∧ q = ↑(-t) := by
  cases p with
  | bot => simp at h
  | coe a =>
    cases q with
    | bot => simp at h
    | coe b =>
      rw [← WithBot.coe_add] at h
      have h' : a+b = 0 := WithBot.coe_eq_coe.mp h
      exact ⟨a,rfl,congrArg (fun r : ℝ ↦ (r : WithBot ℝ)) (by linarith : b = -a)⟩

theorem extend_real (he : A.Pluripolar E) (hc : IsClosed E)
    (hu : A.PluriharmonicOn (fun x ↦ (r x : ℂ)) Eᶜ) (hb : BoundedNear E r) :
    ∃ v : X → ℝ, A.PluriharmonicOn (fun x ↦ (v x : ℂ)) univ ∧ EqOn v r Eᶜ := by
  obtain ⟨hpos,hneg⟩ := (lemma_2_84 (r := r) hc.isOpen_compl).mp hu
  have hm : BoundedNear E (-r) := hb.mono (fun y ↦ by simp)
  obtain ⟨p,hp,ep,_⟩ := lemma_2_94 he hc hpos hb.above
  obtain ⟨q,hq,eq,_⟩ := lemma_2_94 he hc hneg hm.above
  have h : EqOn (p+q) (fun _ ↦ 0) univ := by
    apply he.determines isOpen_univ (hp.add hq) (psh_constant _ _ _)
    intro y hy
    simp only [Pi.add_apply,ep hy.2,eq hy.2,Plane.ofReal,Pi.neg_apply,← WithBot.coe_add,
      add_neg_cancel,WithBot.coe_zero]
  choose v hv hw using fun y ↦ signs_zero (p := p y) (q := q y) (h (mem_univ y))
  refine ⟨v,(lemma_2_84 isOpen_univ).mpr ⟨?_,?_⟩,fun _ hy ↦ ?_⟩
  · exact hp.congr isOpen_univ (fun _ _ ↦ hv _)
  · exact hq.congr isOpen_univ (fun _ _ ↦ hw _)
  exact WithBot.coe_eq_coe.mp ((hv _).symm.trans (ep hy))

end Removal

end Atlas

end ANNS.ChapterIII.ComplexGeometry
