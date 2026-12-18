module

public import Oka.PerfectDescent

/-! Representatives for classes and a test for boundaries. The two linear tests use only the adjacent differentials of the free complex. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open RingTheory.Sequence
variable {R : Type} [CommRing R] {I J K L : Type}
variable {C E : Cochains R} {j : ℕ} {P : Ideal R} {t : R}
variable {F : Block C j I J} {G : Block C (j+1) J K} {H : Block C (j+2) K L}

theorem Step.cycle (s : Step P F G) (k : Kills P G) {a : I → R}
    (ha : Inside P (F.out a)) : C.d j (F.lift a) = 0 :=
  (s.chain a).trans (k _ ha)

theorem Step.represent (s : Step P F G) (x : C.X j) (h : C.d j x = 0) :
    ∃ (a : I → R) (b : C.X (j-1)), x = C.left j b + F.lift a ∧ Inside P (F.out a) := by
  obtain ⟨a,b,r,t⟩ := s.solve x 0 (h.trans (map_zero _).symm)
    (by rw [map_zero]; exact Inside.zero)
  rw [zero_sub] at t
  exact ⟨a,b,r,by simpa only [neg_neg] using t.neg⟩

theorem Ready.represent (r : Ready P C j F) (x : C.X j) (h : C.d j x = 0) :
    ∃ (a : I → R) (b : C.X (j-1)), x = C.left j b + F.lift a ∧ Inside P (F.out a) := by
  obtain ⟨_,_,s,_⟩ := r.next
  exact s.represent x h

theorem Ready.cycle (r : Ready P C j F) {a : I → R} (ha : Inside P (F.out a)) :
    C.d j (F.lift a) = 0 := by
  obtain ⟨_,_,s,w⟩ := r.next
  exact s.cycle w.kills ha

theorem Step.boundary (s : Step P F G) (k : Kills P G) {a : J → R}
    (h : Inside P (G.out a)) :
    (∃ x, C.d j x = G.lift a) ↔ ∃ v, Inside P (a - F.out v) := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨v,_,_,hv⟩ := s.solve x a hx h
    exact ⟨v,hv⟩
  · rintro ⟨v,hv⟩
    exact ⟨F.lift v,(s.chain v).trans (k.eq hv).symm⟩
end Oka.Grauert.Perfect
