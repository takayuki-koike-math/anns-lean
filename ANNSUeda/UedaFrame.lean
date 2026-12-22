module

public import ANNSUeda.FrameToFlat

/-! # ANNS IV.8.13. Triviality on the neighbourhood germ and linear defining equations. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

variable {J K L : Type} {Ω Ψ : Set X}
  {A : System C J Ω} {B : System C K Ψ}

variable [T2Space X]
namespace System

theorem frame_of_linearizes (h : interior C = ∅) (hl : A.Linearizes) :
    (A.ueda h).TrivialNear C := by
  obtain ⟨K,_,W,B,ι,_,hm,hb⟩ := hl
  choose a ha hn he using fun i =>
    Cartier.global_ratio A.toCover B.toCover (ι i) i h
  have hs : ∀ i, B.domain i ⊆ A.domain (ι i) ∩ B.domain i :=
    fun i _ hx => ⟨hm.sub i hx,hx⟩
  have E : ∀ i x,x ∈ B.domain i → A.coord (ι i) x = a i x * B.coord i x :=
    fun i x hx => he i x (hs i hx)
  refine Line.Refined.trivial (P := A.ueda h) (K := K) {
    V := B.domain
    isOpen := B.isOpen
    covers := B.covers
    ι := ι
    sub := hm.sub
    a := a
    hol := fun i => (ha i).mono (hs i)
    ne := fun i _ hx => hn i _ (hs i hx)
    eqn := ?_
  }
  intro i j x hx
  have hg := ((A.ueda h).hol (ι i) (ι j)).continuousOn.mono
    (inter_subset_inter (hm.sub i) (hm.sub j))
  apply Cartier.cancel B.toCover i h ((B.isOpen i).inter (B.isOpen j)) inter_subset_left
    ((ha i).continuousOn.mono (inter_subset_left.trans (hs i)))
    (hg.mul ((ha j).continuousOn.mono (inter_subset_right.trans (hs j)))) _ hx
  intro y hy
  change a i y * B.coord i y = (A.ueda h).g (ι i) (ι j) y * a j y * B.coord i y
  rw [← E i y hy.1,A.ueda_eq h _ _ y ⟨hm.sub i hy.1,hm.sub j hy.2⟩,E j y hy.2,
    hb i j y hy,hm.transition i j y hy]
  ring

theorem ueda_trivial_iff (hs : Smooth C) (hc : IsCompact C) (ha : A.Order 1)
    (h : interior C = ∅) : (A.ueda h).TrivialNear C ↔ A.Linearizes :=
  ⟨A.linearizes_of_frame h hs hc ha,frame_of_linearizes h⟩

/-- The answer does not depend on the chosen unitary extension. -/
theorem ueda_invariant (hs : Smooth C) (hc : IsCompact C)
    (ha : A.Order 1) (hb : B.Order 1) (h : interior C = ∅) :
    (A.ueda h).TrivialNear C ↔ (B.ueda h).TrivialNear C := by
  rw [ueda_trivial_iff hs hc ha h,ueda_trivial_iff hs hc hb h,
    linearizes_iff hs hc ha,linearizes_iff hs hc hb]

end System

end
end ANNS.ChapterIV.SmoothCurve
