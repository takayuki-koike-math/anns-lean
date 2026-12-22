module

public import ANNS.ChapterIII.FlatSectionCocycle
public import ANNS.ChapterIII.BundleActualAtlas

/-! # ANNS V.4.7. The frame convention for holomorphic line bundle cocycles -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FlatPrimitive

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry HolBundle Presentation Dolbeault ComplexTangent
open scoped Bundle ContDiff Manifold Topology
variable {X : Type} [TopologicalSpace X] {A : Atlas X}
variable {n p q : ℕ} {J : Type} {U : J → Opens X} {W T : Opens X}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (Bundle.TotalSpace (H 1) V)]
variable {P : Presentation A V 1}
open Atlas Set
open scoped Matrix
variable {x : X} {i j : P.I} {f : X → ℂ}

def factor (P : Presentation A V 1) (i j : P.I) (x : X) : ℂ :=
  (P.transition i j x).val 0 0

theorem change_read (hi : x ∈ P.U i) (hj : x ∈ P.U j) (v : V x) :
    P.read i x v 0 = factor P i j x * P.read j x v 0 := by
  have e := congrFun (P.transition_apply hi hj (P.read j x v)) 0
  rw [P.write_read hj] at e
  simpa only [factor,Matrix.mulVec,dotProduct,Fin.sum_univ_one] using e.symm

def writeHol (e : W ≤ P.U i) (h : ∀ x ∈ W, A.Good f x) : P.HolSections W := by
  let s := fun x => P.write i x (fun _ => f x)
  refine ⟨fun y => s y.val,?_⟩
  apply (P.section_criterion _ s (fun _ => rfl)).mpr
  intro y hy
  exact P.good_write (e hy) (good_pi.mpr fun _ => h y hy)

theorem writeHol_read (e : W ≤ P.U i) (h : ∀ x ∈ W, A.Good f x) (hx : x ∈ W) :
    P.read i x ((writeHol e h).val ⟨x,hx⟩) 0 = f x :=
  congrFun (P.read_write (e hx) (fun _ => f x)) 0

def Holomorphic (U : J → Opens X) (a : J → J → X → ℂ) : Prop :=
  ∀ i j x, x ∈ U i → x ∈ U j → A.Good (a i j) x

def Cocycle (U : J → Opens X) (ρ a : J → J → X → ℂ) : Prop :=
  ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
    ρ i j x * a j k x - a i k x + a i j x = 0

variable {a : J → J → X → ℂ} {l : J → P.I}
    (hl : ∀ i, U i ≤ P.U (l i)) (ha : Holomorphic (A := A) U a)

def fromFrame : HolEdges P U := fun i j =>
  writeHol (inf_le_left.trans (hl i)) (f := a i j) (fun x hx => ha i j x hx.1 hx.2)

theorem fromFrame_read (i j : J) (hi : x ∈ U i) (hj : x ∈ U j) :
    P.read (l i) x ((fromFrame hl ha i j).val ⟨x,hi,hj⟩) 0 = a i j x :=
  writeHol_read _ _ _

theorem fromFrame_closed (hc : Cocycle U (fun i j => factor P (l i) (l j)) a) :
    HolClosed (fromFrame hl ha) := by
  intro i j k y hi hj hk
  apply (Function.LeftInverse.injective (P.write_read (hl i hi)))
  funext m
  rw [Subsingleton.elim m 0,map_add,map_sub,map_zero,Pi.add_apply,Pi.sub_apply,
    Pi.zero_apply,change_read (hl i hi) (hl j hj),fromFrame_read hl ha j k hj hk,
    fromFrame_read hl ha i k hi hk,fromFrame_read hl ha i j hi hj]
  exact hc i j k y hi hj hk

end ANNS.ChapterIII.FlatPrimitive
