module

public import Oka.PerfectCorrection

/-! Reduction of the finite free comparison by a regular parameter. All matrices keep their original entries; only the representative maps are composed. -/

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

variable {e : Arrow C E}

theorem Reduction.step (a : Reduction P t e) (s : Step P F G) (r : Ready P C (j+1) G) :
    Step (P ⊔ Ideal.span {t}) (F.push e) (G.push e) := by
  obtain ⟨_,_,g,k⟩ := r.next
  refine ⟨a.kills s.kills,?_,s.square,?_⟩
  · intro x
    change E.d _ (e.apply _ _) = e.apply _ _
    rw [← e.comm,s.chain]
    rfl
  · intro x v h l
    obtain ⟨y,w,hy,hw,z,m⟩ := a.correct g k.kills h l
    obtain ⟨c,b,hc,hb⟩ := s.solve y w z m
    refine ⟨c,e.apply (j-1) b,?_,?_⟩
    · rw [← hy,hc,map_add,e.prev]
      rfl
    · change Inside _ (v - F.out c)
      rw [← sub_add_sub_cancel v w (F.out c)]
      exact hw.add (hb.mono le_sup_left)

theorem Reduction.vanish (a : Reduction P t e) {i : ℕ}
    (h : Subsingleton (C.X i)) : Subsingleton (E.X i) :=
  (a.onto i).subsingleton

theorem Reduction.ready (a : Reduction P t e) (r : Ready P C j F) :
    Ready (P ⊔ Ideal.span {t}) E j (F.push e) := by
  induction r with
  | top j h =>
    have z : (Block.blank C j).push e = Block.blank E j := by
      simp [Block.blank, Block.push]
    rw [z]
    exact .top j fun i hi => a.vanish (h i hi)
  | cons s r ih => exact .cons (a.step s r) ih
end Oka.Grauert.Perfect
