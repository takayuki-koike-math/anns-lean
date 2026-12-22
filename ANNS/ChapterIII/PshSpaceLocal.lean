module

public import ANNS.ChapterIII.PshSpaceGerms

/-! # ANNS III.2.87. Plurisubharmonic, strict and real Cᵏ germs. The joint condition uses a single extension. -/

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

open Strict

def ps : Condition (WithBot ℝ) := fun _ S g ↦ Psh S g

def strict : Condition (WithBot ℝ) := fun _ S g ↦ StrictOn S g

def smooth (l : ℕ∞ω) : Condition ℝ := fun _ S g ↦ ContDiffOn ℝ l g S

def joint (l : ℕ∞ω) (p : Condition (WithBot ℝ)) : Condition ℝ :=
  fun n S g ↦ ContDiffOn ℝ l g S ∧ p n S (Plane.ofReal g)

abbrev PshAt (A : Functions X) (g : X → WithBot ℝ) (x : X) := Extends A ps g x

abbrev StrictPshAt (A : Functions X) (g : X → WithBot ℝ) (x : X) := Extends A strict g x

abbrev CkAt (A : Functions X) (l : ℕ∞ω) (g : X → ℝ) (x : X) := Extends A (smooth l) g x

abbrev CkPshAt (A : Functions X) (l : ℕ∞ω) (g : X → ℝ) (x : X) := Extends A (joint l ps) g x

abbrev CkStrictAt (A : Functions X) (l : ℕ∞ω) (g : X → ℝ) (x : X) :=
  Extends A (joint l strict) g x

theorem restrict_ps : Restricts ps :=
  fun hi h ↦ Psh.mono h hi

theorem restrict_strict : Restricts strict :=
  fun hi h y hy ↦ h y (hi hy)

theorem restrict_smooth (l : ℕ∞ω) : Restricts (smooth l) :=
  fun hi h ↦ ContDiffOn.mono h hi

theorem restrict_joint (l : ℕ∞ω) {p : Condition (WithBot ℝ)} (hp : Restricts p) :
    Restricts (joint l p) :=
  fun hi h ↦ ⟨h.1.mono hi,hp hi h.2⟩

theorem StrictPshAt.psh {g : X → WithBot ℝ} (h : StrictPshAt A g x) :
    PshAt A g x := Extends.mono h fun _ _ _ h ↦ StrictOn.psh h

theorem CkPshAt.split {g : X → ℝ} {l : ℕ∞ω} (h : CkPshAt A l g x) :
    CkAt A l g x ∧ PshAt A (Plane.ofReal g) x :=
  ⟨Extends.mono h (fun _ _ _ h ↦ h.1),Extends.map h (fun t : ℝ ↦ (t : WithBot ℝ))
    (Q := ps) (fun _ _ _ h ↦ h.2)⟩

theorem CkStrictAt.split {g : X → ℝ} {l : ℕ∞ω} (h : CkStrictAt A l g x) :
    CkAt A l g x ∧ StrictPshAt A (Plane.ofReal g) x ∧ CkPshAt A l g x :=
  ⟨Extends.mono h (fun _ _ _ h ↦ h.1),Extends.map h (fun t : ℝ ↦ (t : WithBot ℝ))
    (Q := strict) (fun _ _ _ h ↦ h.2),Extends.mono h (fun _ _ _ h ↦ ⟨h.1,StrictOn.psh h.2⟩)⟩

end ANNS.ChapterIII.Plurisubharmonic.Space
