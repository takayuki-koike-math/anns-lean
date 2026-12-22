module

public import ANNSUedaBridge.NeighborhoodPicTrans

/-! # ANNS IV.6.9, IV.7.3. Tensor product and dual respect changes of frame. -/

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
variable {A B D E : Atlas C}

def Change.tensor (g : A.Change B) (h : D.Change E) :
    (A.tensor D).Change (B.tensor E) where
  I := g.I × h.I
  V i := g.V i.1 ∩ h.V i.2
  isOpen i := (g.isOpen i.1).inter (h.isOpen i.2)
  covers x hx := by
    obtain ⟨i,hi⟩ := g.contains hx
    obtain ⟨j,hj⟩ := h.contains hx
    exact mem_iUnion.mpr ⟨(i,j),hi,hj⟩
  left i := (g.left i.1,h.left i.2)
  right i := (g.right i.1,h.right i.2)
  fst i := inter_subset_inter (g.fst i.1) (h.fst i.2)
  snd i := inter_subset_inter (g.snd i.1) (h.snd i.2)
  a i x := g.a i.1 x * h.a i.2 x
  hol i := ((g.hol _).mono inter_subset_left).mul ((h.hol _).mono inter_subset_right)
  ne i x hx := mul_ne_zero (g.ne i.1 _ hx.1) (h.ne i.2 _ hx.2)
  eqn i j x hx := by
    dsimp only [Atlas.tensor]
    rw [mul_mul_mul_comm,g.eqn _ _ _ ⟨hx.1.1,hx.2.1⟩,h.eqn _ _ _ ⟨hx.1.2,hx.2.2⟩,
      mul_mul_mul_comm]

def Change.dual (g : A.Change B) : A.dual.Change B.dual where
  I := g.I
  V := g.V
  isOpen := g.isOpen
  covers := g.covers
  left := g.left
  right := g.right
  fst := g.fst
  snd := g.snd
  a i x := (g.a i x)⁻¹
  hol i := (g.hol i).inv₀ (g.ne i)
  ne i x hx := inv_ne_zero (g.ne i x hx)
  eqn i j x hx := by
    dsimp only [Atlas.dual]
    rw [← mul_inv,← mul_inv,g.eqn i j x hx]

theorem Same.tensor (g : A.Same B) (h : D.Same E) : (A.tensor D).Same (B.tensor E) := by
  obtain ⟨g⟩ := g
  obtain ⟨h⟩ := h
  exact ⟨g.tensor h⟩

theorem Same.dual (g : A.Same B) : A.dual.Same B.dual := g.map Change.dual

end Atlas
end AnalyticPicard

end
end ANNS.ChapterIV.SmoothCurve
