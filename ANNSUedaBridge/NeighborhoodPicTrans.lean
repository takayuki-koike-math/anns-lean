module

public import ANNSUedaBridge.NeighborhoodPicChange

/-! # ANNS IV.6.9, IV.7.3. Composition of refined identifications. -/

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

theorem change_product (a b c d e f g h r s t : ℂ)
    (ha : a * e = f * b) (hc : c * g = h * d) (hs : r * h = t) (hu : e * s = t) :
    a * r * c * g = f * (b * s * d) := by
  rw [mul_assoc _ c g,hc,← mul_assoc, mul_assoc a r h,hs,← hu,← mul_assoc,ha]
  ring

theorem Change.contains (g : A.Change B) {x : X} (hx : x ∈ C) : ∃ i, x ∈ g.V i :=
  mem_iUnion.mp (g.covers hx)

def Change.trans (g : A.Change B) (h : B.Change D) : A.Change D where
  I := g.I × h.I
  V i := g.V i.1 ∩ h.V i.2
  isOpen i := (g.isOpen i.1).inter (h.isOpen i.2)
  covers x hx := by
    obtain ⟨i,hi⟩ := g.contains hx
    obtain ⟨j,hj⟩ := h.contains hx
    exact mem_iUnion.mpr ⟨(i,j),hi,hj⟩
  left i := g.left i.1
  right i := h.right i.2
  fst i := inter_subset_left.trans (g.fst i.1)
  snd i := inter_subset_right.trans (h.snd i.2)
  a i x := g.a i.1 x * B.line.g (g.right i.1) (h.left i.2) x * h.a i.2 x
  hol i := by
    apply ContMDiffOn.mul
    · apply ContMDiffOn.mul
      · exact (g.hol _).mono inter_subset_left
      exact (B.line.hol _ _).mono (inter_subset_inter (g.snd _) (h.fst _))
    exact (h.hol _).mono inter_subset_right
  ne i x hx := mul_ne_zero (mul_ne_zero (g.ne _ _ hx.1)
    (B.line.ne _ _ _ ⟨g.snd _ hx.1,h.fst _ hx.2⟩)) (h.ne _ _ hx.2)
  eqn i j x hx := by
    have ei := g.snd i.1 hx.1.1
    have ej := g.snd j.1 hx.2.1
    have fi := h.fst i.2 hx.1.2
    have fj := h.fst j.2 hx.2.2
    exact change_product _ _ _ _ _ _ _ _ _ _ _ (g.eqn _ _ _ ⟨hx.1.1,hx.2.1⟩)
      (h.eqn _ _ _ ⟨hx.1.2,hx.2.2⟩) (B.line.law _ _ _ _ ⟨⟨ei,fi⟩,fj⟩)
      (B.line.law _ _ _ _ ⟨⟨ei,ej⟩,fj⟩)

theorem Same.trans (g : A.Same B) (h : B.Same D) : A.Same D := by
  obtain ⟨g⟩ := g
  obtain ⟨h⟩ := h
  exact ⟨g.trans h⟩

end Atlas
end AnalyticPicard

end
end ANNS.ChapterIV.SmoothCurve
