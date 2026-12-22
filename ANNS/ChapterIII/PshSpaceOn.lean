module

public import ANNS.ChapterIII.PshStrictEmbedding

/-! # ANNS III.2.87. Upper semicontinuity and the intrinsic conditions on any open window or on the entire space. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Space

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent TopologicalSpace CategoryTheory
open Oka.Stein Oka.Grauert Oka.Transfer

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Functions X} {B : Functions Y} {C : Functions Z} {x : X} {y : Y}
    {n m k : ℕ} {D : Type} {u : X → D} {U V : Opens X} {f : TopCat.of X ⟶ TopCat.of Y}

def HasOn (A : Functions X) (P : Condition D) (u : X → D) (W : Set X) : Prop :=
  ∀ x ∈ W, Extends A P u x

abbrev PshOn (A : Functions X) (u : X → WithBot ℝ) (W : Set X) := HasOn A ps u W

abbrev StrictPshOn (A : Functions X) (u : X → WithBot ℝ) (W : Set X) := HasOn A strict u W

abbrev CkOn (A : Functions X) (l : ℕ∞ω) (g : X → ℝ) (W : Set X) := HasOn A (smooth l) g W

abbrev CkPshOn (A : Functions X) (l : ℕ∞ω) (g : X → ℝ) (W : Set X) := HasOn A (joint l ps) g W

abbrev CkStrictOn (A : Functions X) (l : ℕ∞ω) (g : X → ℝ) (W : Set X) :=
  HasOn A (joint l strict) g W

variable {W T : Set X} {P : Condition D} {l : ℕ∞ω} {g : X → WithBot ℝ} {w : X → ℝ}

theorem HasOn.mono (h : HasOn A P u W) (hs : T ⊆ W) : HasOn A P u T :=
  fun _ hy ↦ h _ (hs hy)

theorem HasOn.congr {v : X → D} (h : HasOn A P u W) (ho : IsOpen W) (he : EqOn u v W) :
    HasOn A P v W :=
  fun _ hy ↦ (h _ hy).congr (he.eventuallyEq_of_mem (ho.mem_nhds hy))

theorem closed_on (hP : Restricts P) :
    HasOn A P u W ↔ ∀ x ∈ W, ClosedExtension A P u x :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ closed_iff hP

theorem StrictPshOn.psh (h : StrictPshOn A g W) : PshOn A g W :=
  fun _ hy ↦ StrictPshAt.psh (h _ hy)

theorem PshAt.upper (h : PshAt A g x) : UpperSemicontinuousAt g x := by
  obtain ⟨a,S,v,ho,hx,hv,he⟩ := h
  intro b hb
  rw [he.eq_of_nhds] at hb
  have h' := Psh.upper hv (a.j x) hx b hb
  rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds hx)] at h'
  filter_upwards [he,a.continuousAt.eventually h'] with y hy hy'
  exact hy.trans_lt hy'

theorem PshOn.upper (h : PshOn A g W) : UpperSemicontinuousOn g W :=
  fun _ hx ↦ (PshAt.upper (h _ hx)).upperSemicontinuousWithinAt W

theorem CkAt.cont (h : CkAt A l w x) : ContinuousAt w x := by
  obtain ⟨a,S,v,ho,hx,hv,he⟩ := h
  exact ((ContDiffOn.continuousOn hv |>.continuousAt (ho.mem_nhds hx)).comp a.continuousAt).congr
    he.symm

theorem CkOn.cont (h : CkOn A l w W) : ContinuousOn w W :=
  fun _ hx ↦ (CkAt.cont (h _ hx)).continuousWithinAt

end ANNS.ChapterIII.Plurisubharmonic.Space
