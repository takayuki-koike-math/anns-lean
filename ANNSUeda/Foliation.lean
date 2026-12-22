module

public import ANNSUeda.Plaques

/-! # ANNS IV.8.13. An atlas of product disks and an entire leaf. -/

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

variable {J K L : Type} {Ω Ψ Θ : Set X} {m n : ℕ}
  {A : System C J Ω} {B : System C K Ψ} {D : System C L Θ}

/-- A nonsingular holomorphic foliation on a neighborhood of C, written
using finitely many genuine flow boxes. The transverse coordinates have
the prescribed unitary linear transitions and the zero leaf is C. -/
def System.Foliates (A : System C J Ω) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (Ψ : Set X) (B : System C K Ψ) (ι : K → J),
    A.Matches B ι ∧ B.Linear ∧
    ∃ (t : Finset C) (F : Boxes B.toCover ↥t),
      IsOpen F.region ∧ C ⊆ F.region ∧ F.region ⊆ Ω ∧
      (∀ i j x,x ∈ (F.chart i).domain ∩ (F.chart j).domain →
        (F.chart i).normalCoordinate x =
          A.transition (ι (F.index i)) (ι (F.index j)) x * (F.chart j).normalCoordinate x) ∧
      (∀ i z,(F.plaque i z).Nonempty → IsPathConnected (F.plaque i z)) ∧
      ∀ x ∈ C,F.leaf x = C

theorem System.Linearizes.foliates (h : A.Linearizes) (hs : Smooth C)
    (hc : IsCompact C) (hk : _root_.IsConnected C) : A.Foliates := by
  obtain ⟨K,hK,Ψ,B,ι,_,hm,hl⟩ := h
  obtain ⟨t,⟨F⟩⟩ := boxes hs hc B.toCover
  refine ⟨K,hK,Ψ,B,ι,hm,hl,t,F,F.isOpen,F.covers,?_,?_,F.disk,F.center_leaf hk⟩
  · exact iUnion_subset fun i => (F.sub i).trans ((hm.sub _).trans (A.subordinate _))
  intro i j x hx
  have he : x ∈ B.domain (F.index i) ∩ B.domain (F.index j) :=
    ⟨F.sub i hx.1,F.sub j hx.2⟩
  rw [F.coordinate i hx.1,F.coordinate j hx.2,hl _ _ x he,hm.transition _ _ x he]

theorem System.Foliates.infinite [T2Space X] (h : A.Foliates) : A.Infinite := by
  obtain ⟨K,_,Ψ,B,ι,hm,hl,_⟩ := h
  exact fun n => ⟨K,Ψ,B,ι,hm,hl.order _⟩

theorem System.foliates_iff [T2Space X] (hs : Smooth C) (hc : IsCompact C)
    (hk : _root_.IsConnected C) (ha : A.Order 1) :
    A.Foliates ↔ Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C := by
  constructor
  · rintro ⟨K,hK,Ψ,B,_,_,hl,_⟩
    exact ⟨K,hK,Ψ,⟨B.toFlat hl⟩⟩
  exact fun h => ((System.linearizes_iff hs hc ha).mpr h).foliates hs hc hk

end
end ANNS.ChapterIV.SmoothCurve
