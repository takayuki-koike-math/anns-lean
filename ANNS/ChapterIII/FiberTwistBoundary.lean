module

public import ANNS.ChapterIII.FiberTwistClosed

/-! # ANNS III.2.206–209. Scalar primitives and equality of the corresponding right-derived classes -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2520000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Twist

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open UedaEstimate UedaEstimate.Bundle
variable {X : TopCat.{0}} {I : Type} {U : I → Opens X}
variable (B : ComplexGeometry.Atlas X) {a : Edges U Torus}
variable {M : Modules.Mod B.object.space.toRingedSpace}
variable (b : ∀ i, Frame M (U i))
variable {W : Opens X} {i j k : I} {s : I → X → ℂ} {l m : I → I → X → ℂ}

def Resolves (B : ComplexGeometry.Atlas X) (a : Edges U Torus)
    (l : I → I → X → ℂ) : Prop :=
  ∃ f : I → X → ℂ, Hol B U f ∧ ∀ i j x, x ∈ U i → x ∈ U j →
    transition a i j x * f j x - f i x = l i j x

variable (hu : iSup U = ⊤) (p : Presents (R := B.object) b hu a)

include p in
theorem boundary_iff (t : Cochains M U 1)
    (e : ∀ i j (x : ↥(U i ⊓ U j)), oneValues B b t (i,j) x.val = l i j x) :
    (∃ v : Cochains M U 0, differential M U v = t) ↔ Resolves B a l := by
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨_,zero_hol B b v,?_⟩
    intro i j x hi hj
    exact (actual_delta B b hu p v i j ⟨x,hi,hj⟩).symm.trans (e i j ⟨x,hi,hj⟩)
  rintro ⟨f,hf,k⟩
  refine ⟨writeZero B b hf,one_ext B b ?_⟩
  intro i j x
  rw [actual_delta B b hu p,e]
  change transition a i j x.val * zeroValues B b (writeZero B b hf) j x.val -
    zeroValues B b (writeZero B b hf) i x.val = _
  rw [writeZero_eval B b hf (i:=j) ⟨x.val,x.property.2⟩,
    writeZero_eval B b hf (i:=i) ⟨x.val,x.property.1⟩]
  exact k i j x x.property.1 x.property.2

def derived (h : HolPairs B U l) (e : Relation a l) : CechOne.HOne M :=
  CechOne.derived M hu _ (closed B b hu p h e)

theorem derived_zero (h : HolPairs B U l) (e : Relation a l) :
    derived B b hu p h e = 0 ↔ Resolves B a l := by
  unfold derived
  exact (CechOne.derived_zero M hu _ _).trans
    (boundary_iff B b hu p _ (fun _ _ x => writeOne_eval B b h x))

theorem derived_eq (h : HolPairs B U l) (e : Relation a l) (k : HolPairs B U m)
    (d : Relation a m) :
    derived B b hu p h e = derived B b hu p k d ↔
      Resolves B a (fun i j x => l i j x - m i j x) := by
  unfold derived
  refine (CechOne.derived_eq M hu _ _ _ _).trans (boundary_iff B b hu p _ ?_)
  intro i j x
  rw [one_sub,writeOne_eval,writeOne_eval]

theorem resolves_iff {n : ℤ} :
    Resolves B ((-n) • a) l ↔ Overlap.SolvableAt B a n l := by
  unfold Resolves Overlap.SolvableAt Overlap.equationAt
  simp only [transition_power]

end ANNS.ChapterIII.FiberExpansion.Twist
