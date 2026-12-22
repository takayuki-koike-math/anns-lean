module

public import ANNSUedaBridge.JetLiftMarked

/-! # ANNS IV.8.3. The comparison on a reduced Cartier curve, including prescribed reductions. -/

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
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

variable {J K : Type} {Ω Ψ : Set X} {m n : ℕ}
variable {A : System C J Ω} {B : System C K Ψ}
namespace System

variable [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C)
  (h : interior C = ∅) (ha : A.Order 1)
include hr hc ha

/-- The equivalence with fixed normal frames also on a possibly singular
compact reduced curve in the surface. -/
theorem reduced_lemma_8_3 (n : ℕ) : (A.ueda h).JetTrivial C n ↔ A.Attains (n+1) := by
  refine ⟨fun ht => ?_,jet_of_attains h⟩
  obtain ⟨s,hs,he⟩ := Line.prescribed_frame hr hc A.covers ht
    (centerFrame h ha) (centerFrame_generates h ha)
  obtain ⟨L,hl⟩ := s.lifts (s.nonvanishing hs) A.covers
  have hg : L.Glues (A.ueda h) n := by
    intro i j x hx
    apply Ideal.Quotient.eq.mp
    rw [map_mul,hl i x ⟨hx.1,hx.2.1⟩,hl j x ⟨hx.1,hx.2.2⟩]
    exact s.eqn (L.ι i) (L.ι j) ⟨x,hx.1⟩ (L.sub i hx.2.1) (L.sub j hx.2.2)
  refine ⟨C,_,A.adjustedSystem L,L.ι,adjusted_matches L ?_,A.adjusted_order L h hg⟩
  intro i x hx
  let p : C := ⟨x,hx.1⟩
  let q : (A.ueda h).patches C (L.ι i) := ⟨p,L.sub i hx.2⟩
  have e : Ideal.Quotient.mk (ideal C x ^ (0+1)) (L.entry i x hx.2) =
      ((s.cut (Nat.zero_le n)).part (L.ι i)).val q :=
    congrArg (pointTruncate (E := ℂ × ℂ) C (Nat.zero_le n) p) (hl i x hx)
  rw [he] at e
  have hd : L.entry i x hx.2 - 1 ∈ ideal C x ^ (0+1) :=
    Ideal.Quotient.eq.mp (e.trans (map_one _).symm)
  simpa only [zero_add,pow_one] using hd

theorem formal_iff_attains :
    (A.ueda h).formalClass A.covers = 1 ↔ A.Infinite := by
  rw [← Line.proposition_6_7 hr hc ha]
  exact forall_congr' fun n => reduced_lemma_8_3 hr hc h ha n

theorem lifts_center_iff :
    A.Infinite ↔ ∃ s : (A.ueda h).CompatibleSections C,
      s.jet 0 = centerFrame h ha ∧ ∀ n,(s.jet n).Generates := by
  rw [← formal_iff_attains hr hc h ha]
  refine ⟨fun hf => Line.compatible_prescribed hr hc A.covers hf _
    (centerFrame_generates h ha),?_⟩
  rintro ⟨s,_,hs⟩
  exact (Line.lemma_6_6 _ A.covers).mpr ⟨s,(s.jet 0).nonvanishing (hs 0)⟩

end System

end
end ANNS.ChapterIV.SmoothCurve
