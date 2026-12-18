module

public import Oka.PerfectCochains

/-! A finite free comparison continuing to the right. The inductive witness is bounded and admits one more empty step above its last term. -/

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

inductive Ready (P : Ideal R) (C : Cochains R) :
    ∀ (j : ℕ) {I J : Type}, Block C j I J → Prop
  | top (j : ℕ) (h : ∀ i ≥ j, Subsingleton (C.X i)) :
      Ready P C j (Block.blank C j)
  | cons {j : ℕ} {I J K : Type} {F : Block C j I J} {G : Block C (j+1) J K}
      (s : Step P F G) (r : Ready P C (j+1) G) : Ready P C j F

theorem Step.blank (P : Ideal R) (h : Subsingleton (C.X j)) :
    Step P (Block.blank C j) (Block.blank C (j+1)) := by
  constructor
  · intro _ _
    rfl
  · intro x
    simp [Block.blank]
  · intro _
    rfl
  · intro x a _ _
    exact ⟨0,0,h.elim _ _,fun i => i.elim⟩

theorem Ready.next (r : Ready P C j F) :
    ∃ K : Type, ∃ G : Block C (j+1) J K, Step P F G ∧ Ready P C (j+1) G := by
  cases r with
  | top j h => exact ⟨Empty,_,Step.blank P (h j le_rfl),
      .top _ fun i e => h i ((Nat.le_succ j).trans e)⟩
  | cons s t => exact ⟨_,_,s,t⟩

theorem Ready.kills (r : Ready P C j F) : Kills P F := by
  obtain ⟨_,_,s,_⟩ := r.next
  exact s.kills

theorem Ready.bounded (r : Ready P C j F) :
    ∃ n, ∀ i ≥ n, Subsingleton (C.X i) := by
  induction r with
  | top j h => exact ⟨j,h⟩
  | cons _ _ ih => exact ih

theorem Kills.initial (F : Block C j I J) : Kills ⊥ F := by
  intro x hx
  rw [Inside.bottom.mp hx,map_zero]

theorem Kills.eq (h : Kills P F) {x y : I → R} (e : Inside P (x-y)) :
    F.lift x = F.lift y :=
  sub_eq_zero.mp ((map_sub _ _ _).symm.trans (h _ e))
end Oka.Grauert.Perfect
