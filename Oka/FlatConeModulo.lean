module

public import Oka.FlatConeLift

/-! Bounded termwise flat comparisons descend modulo an arbitrary ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R : Type} [CommRing R] {I J K L : Type}
variable {C E : Cochains R} {j : ℕ} {P : Ideal R} {t : R}
variable {F : Block C j I J} {G : Block C (j+1) J K} {H : Block C (j+2) K L}
variable {e : Arrow C E}

theorem Modulo.step (a : Modulo P e) (h : TermFlat C) (s : Step ⊥ F G)
    (r : Ready ⊥ C (j+1) G) : Step P (F.push e) (G.push e) := by
  refine ⟨a.kills F,?_,s.square,?_⟩
  · intro x
    change E.d _ (e.apply _ _) = e.apply _ _
    rw [← e.comm,s.chain]
    rfl
  · intro x v t l
    obtain ⟨y,w,hy,hw,z,m⟩ := a.correct h r t l
    obtain ⟨c,b,hc,hb⟩ := s.solve y w z m
    refine ⟨c,e.apply (j-1) b,?_,?_⟩
    · rw [← hy,hc,map_add,e.prev]
      rfl
    · change Inside _ (v - F.out c)
      rw [← sub_eq_zero.mp (Inside.bottom.mp hb)]
      exact hw

theorem Modulo.ready (a : Modulo P e) (h : TermFlat C) (r : Ready ⊥ C j F) :
    Ready P E j (F.push e) := by
  induction r with
  | top j t =>
    have z : (Block.blank C j).push e = Block.blank E j := by
      simp [Block.blank,Block.push]
    rw [z]
    exact .top j fun i hi => by have := t i hi; exact (a.onto i).subsingleton
  | cons s r ih => exact .cons (a.step h s r) ih

theorem Presents.modulo {A : (I → R) →ₗ[R] (J → R)} {B : (J → R) →ₗ[R] (K → R)}
    (m : Presents C j ⊥ A B) (a : Modulo P e) (h : TermFlat C) :
    Presents E j P A B := by
  obtain ⟨F,G,rfl,rfl,s,r⟩ := m
  exact ⟨F.push e,G.push e,rfl,rfl,a.step h s r,a.ready h r⟩
end Oka.Grauert.Perfect
