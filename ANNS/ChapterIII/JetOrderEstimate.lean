module

public import ANNS.ChapterIII.JetCochains

/-! # ANNS V.4.8. Vanishing normal order from a local estimate in the ambient space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2460000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.NormalJet

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry ComplexTangent
open Atlas Filter Set
open scoped Topology ContDiff Manifold ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {n m k l : ℕ} {J : Type}
    {x : X} {z : S} {i j : J}
variable (B : IsSubmanifold A S) (P : Patches A S J n)
variable {ρ t a : J → J → X → ℂ}
namespace Patches
variable {P} {f : X → ℂ}

theorem normal_good (hx : x ∈ (P.frame i).domain) : A.Good (P.w i) x :=
  good_pi.mp ((good_chart (P.frame i).admitted hx).postcomp
    ((Slice.last n 1).analyticAt _)) 0

theorem propagate {C : ℝ} (hx : x ∈ (P.frame i).domain) (hf : A.Good f x)
    (h : ∀ᶠ y in 𝓝 x, ‖P.w i y * f y‖ ≤ C * ‖P.w i y‖ ^ (k+1)) :
    ‖f x‖ ≤ C * ‖P.w i x‖ ^ k := by
  by_contra! hh
  have ht : ContinuousAt (fun y => C * ‖P.w i y‖ ^ k) x :=
    continuousAt_const.mul ((normal_good hx).continuousAt.norm.pow _)
  have hs := ht.eventually_lt hf.continuousAt.norm hh
  apply P.often_ne hx
  filter_upwards [h,hs] with y hy hlt hn
  rw [norm_mul,pow_succ',mul_left_comm C] at hy
  exact (not_lt_of_ge hy) (mul_lt_mul_of_pos_left hlt (norm_pos_iff.mpr hn))

theorem of_estimate {C : ℝ} (hi : z ∈ P.U i) (hf : A.Good f z.val)
    (he : ∀ᶠ y in 𝓝 z.val, ‖f y‖ ≤ C * ‖P.w i y‖ ^ k) :
    DvdAt A (P.w i) k f z.val := by
  induction k generalizing f with
  | zero =>
    exact ⟨f,hf,Eventually.of_forall fun _ => by rw [pow_zero,one_mul]⟩
  | succ k ih =>
    have hx : z.val ∈ (P.frame i).domain := P.inside i hi
    have hz : ∀ᶠ y in 𝓝 z.val, y ∈ S → f y = 0 := by
      filter_upwards [he,(P.frame i).domain.isOpen.eventually_mem hx] with y hy hd hs
      have hw : P.w i y = 0 := congrFun (((P.frame i).locus y hd).mp hs) 0
      rw [hw,norm_zero,zero_pow (Nat.succ_ne_zero k),mul_zero] at hy
      exact norm_le_zero_iff.mp hy
    obtain ⟨g,hg⟩ := (P.frame i).divide hx hf hz
    have hc : ∀ᶠ y in 𝓝 z.val, f y = P.w i y * g 0 y := by
      filter_upwards [hg] with y hy
      rw [hy.2,Fin.sum_univ_one,mul_comm]
      rfl
    have hle : ∀ᶠ y in 𝓝 z.val, ‖P.w i y * g 0 y‖ ≤ C * ‖P.w i y‖ ^ (k+1) :=
      (hc.and he).mono fun _ h => by rw [← h.1]; exact h.2
    have hq : ∀ᶠ y in 𝓝 z.val, ‖g 0 y‖ ≤ C * ‖P.w i y‖ ^ k := by
      filter_upwards [hg,(P.frame i).domain.isOpen.eventually_mem hx,hle.eventually_nhds]
        with y hy hw hy'
      exact propagate hw (hy.1 0) hy'
    obtain ⟨r,hr,er⟩ := ih (hg.self_of_nhds.1 0) hq
    refine ⟨r,hr,?_⟩
    filter_upwards [hc,er] with y hy ey
    rw [hy,ey,pow_succ',mul_assoc]

def DefectBound (P : Patches A S J n) (ρ a : J → J → X → ℂ) (k : ℕ) : Prop :=
  ∀ i j l (z : S), z ∈ P.U i → z ∈ P.U j → z ∈ P.U l →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 z.val, ‖delta ρ a i j l y‖ ≤ C * ‖P.w i y‖ ^ (k+1)

theorem DefectBound.through (h : P.DefectBound ρ a k) (hρ : P.Unitary ρ) (ha : P.Hol a) :
    P.Through ρ a k := by
  intro i j l z hi hj hl
  obtain ⟨_,_,he⟩ := h i j l z hi hj hl
  exact of_estimate hi (ha.delta_good hρ hi hj hl) he

end Patches

end ANNS.ChapterIII.NormalJet
