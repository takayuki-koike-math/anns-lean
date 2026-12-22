module

public import ANNSUedaBridge.NeighborhoodPicAtlas

/-! # ANNS IV.6.9, IV.7.3. Isomorphisms of line bundles after a common refinement. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  {C : Set X} {p : X}

namespace AnalyticPicard
namespace Atlas
variable (A B D : Atlas C)

/-- Holomorphic identification after a common open refinement about C.
The coefficient sends the B frame to a nonzero multiple of the A frame. -/
structure Change (A B : Atlas C) where
  I : Type
  V : I → Set X
  isOpen : ∀ i, IsOpen (V i)
  covers : C ⊆ ⋃ i, V i
  left : I → A.Index
  right : I → B.Index
  fst : ∀ i, V i ⊆ A.domain (left i)
  snd : ∀ i, V i ⊆ B.domain (right i)
  a : I → X → ℂ
  hol : ∀ i, ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (a i) (V i)
  ne : ∀ i x, x ∈ V i → a i x ≠ 0
  eqn : ∀ i j x, x ∈ V i ∩ V j →
    a i x * B.line.g (right i) (right j) x = A.line.g (left i) (left j) x * a j x

def Same (A B : Atlas C) := Nonempty (A.Change B)

theorem same_refine (f : A.Index → B.Index)
    (hs : ∀ i, A.domain i ⊆ B.domain (f i))
    (he : ∀ i j x, x ∈ A.domain i ∩ A.domain j →
      A.line.g i j x = B.line.g (f i) (f j) x) : A.Same B := by
  refine ⟨{ I := A.Index
            V := A.domain
            isOpen := A.line.isOpen
            covers := A.covers
            left := id
            right := f
            fst := fun _ => Subset.rfl
            snd := hs
            a := fun _ _ => 1
            hol := fun _ => contMDiffOn_const
            ne := fun _ _ _ => one_ne_zero
            eqn := ?_ }⟩
  intro i j x hx
  rw [one_mul,mul_one]
  exact (he _ _ _ hx).symm

theorem same_refl : A.Same A :=
  same_refine A A id (fun _ => Subset.rfl) (fun _ _ _ _ => rfl)

variable {A B D}

def Change.symm (g : A.Change B) : B.Change A where
  I := g.I
  V := g.V
  isOpen := g.isOpen
  covers := g.covers
  left := g.right
  right := g.left
  fst := g.snd
  snd := g.fst
  a i x := (g.a i x)⁻¹
  hol i := (g.hol i).inv₀ (g.ne i)
  ne i x h := inv_ne_zero (g.ne i x h)
  eqn i j x h := by
    have hi := g.ne i x h.1
    have hj := g.ne j x h.2
    apply mul_left_cancel₀ hi
    rw [← mul_assoc,mul_inv_cancel₀ hi,one_mul,← mul_assoc,g.eqn i j x h,mul_assoc,mul_inv_cancel₀ hj,mul_one]

theorem Same.symm (h : A.Same B) : B.Same A := h.map Change.symm

end Atlas
end AnalyticPicard

end
end ANNS.ChapterIV.SmoothCurve
