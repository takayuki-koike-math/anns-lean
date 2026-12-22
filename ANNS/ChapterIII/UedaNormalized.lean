module

public import ANNS.ChapterIII.UedaWindows
public import ANNS.ChapterIII.UedaGauge

/-! # ANNS III.2.204. A unitary gauge with error controlled by normalized jumps -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate

open Set Metric
set_option backward.defeqAttrib.useBackward true
open ComplexGeometry Filter
open scoped Topology
variable {X J I : Type} [TopologicalSpace X] {A : Atlas X} {U : J → Opens X}
variable {x y : X} {f : X → ℂ}

/- The normalized cochain argument of UedaTypeLinearization is used on a
refinement subordinate to an arbitrary atlas cover. The tᵢⱼ are tested on
individual points of the overlaps throughout. -/
def Hol (A : Atlas X) (U : J → Opens X) (a : J → X → ℂ) : Prop :=
  ∀ i x, x ∈ U i → A.Good (a i) x

def Normalized (U : J → Opens X) (a : J → X → ℂ) : Prop :=
  (∀ i x, x ∈ U i → ‖a i x‖ ≤ 1) ∧
    ∀ e : ℝ, 0 < e → ∃ i x, x ∈ U i ∧ 1 - e < ‖a i x‖

namespace Refinement

attribute [local instance] finite
variable (Q : Refinement A U)

def inner (i : Q.Index) : Set X := Q.patch i

def pull (t : J → J → X → ℂ) (i j : Q.Index) : X → ℂ := t (Q.tag i) (Q.tag j)

theorem transfer [PreconnectedSpace X] :
    ∃ K, 1 ≤ K ∧ ∀ i j, DeficitTransfer Q.inner i j K :=
  finite_cover_deficit_constant Q.inner (fun i => (Q.patch i).isOpen)
    (fun i => (Q.connected i).1) Q.covers

variable {K B : ℝ} {a : J → X → ℂ} {t : J → J → X → ℂ}

theorem normalized_deficit (hK : 1 ≤ K)
    (hT : ∀ i j, DeficitTransfer Q.inner i j K)
    (ha : Hol A U a) (hn : Normalized U a) (ht : Unitary U t)
    (hB : 0 ≤ B) (hδ : Residual U t a B) :
    ∀ i x, x ∈ Q.patch i → 1 - ‖a (Q.tag i) x‖ ≤ 2 * K * B := by
  intro i x hx
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  let d (i : Q.Index) (y : X) := 1 - ‖a (Q.tag i) y‖
  have hd (j : Q.Index) (y : X) (hy : y ∈ Q.inner j) : 0 ≤ d j y :=
    sub_nonneg.mpr (hn.1 _ y (Q.inside j hy))
  have hl (j : Q.Index) (y z : X) (hy : y ∈ Q.inner j) (hz : z ∈ Q.inner j) :
      d j z ≤ 5 * d j y := by
    have h := Q.bound j _ (ha _) (hn.1 _) z y hz hy
    have k := norm_sub_norm_le (a (Q.tag j) y) (a (Q.tag j) z)
    rw [norm_sub_rev] at k
    dsimp [d]
    linarith
  have ho (j k : Q.Index) (y : X) (hj : y ∈ Q.inner j) (hk : y ∈ Q.inner k) :
      d k y ≤ d j y + B := by
    have hh := norm_compare ht hδ (Q.inside j hj) (Q.inside k hk)
    dsimp [d]
    linarith
  apply le_of_forall_pos_le_add
  intro e he
  obtain ⟨j,y,hy,hmax⟩ := hn.2 (e / K) (div_pos he hKpos)
  obtain ⟨l,hlcover⟩ := Q.covers y
  have hcomp := norm_compare ht hδ hy (Q.inside l hlcover)
  have hprop := hT l i d B hB hd hl ho y x hlcover hx
  have heq : K * (e / K) = e := mul_div_cancel₀ e hKpos.ne'
  dsimp [d] at hprop
  nlinarith

theorem normalized_gauge (hK : 1 ≤ K)
    (hT : ∀ i j, DeficitTransfer Q.inner i j K)
    (ha : Hol A U a) (hn : Normalized U a) (ht : Unitary U t)
    (hB : 0 ≤ B) (hδ : Residual U t a B) :
    GaugeBound Q.patch (Q.pull t) ((1 + 20 * K) * B) := by
  have hk : 0 < K := zero_lt_one.trans_le hK
  by_cases hs : 2 * K * B < 1
  · have hdef := Q.normalized_deficit hK hT ha hn ht hB hδ
    choose p hp using fun i : Q.Index => (Q.connected i).1
    have hne (i : Q.Index) : a (Q.tag i) (p i) ≠ 0 := by
      intro hz
      have e := hdef i _ (hp i)
      rw [hz,norm_zero] at e
      linarith
    refine ⟨by positivity,fun i => phase (a (Q.tag i) (p i)),fun i => norm_phase (hne i),?_⟩
    intro i j x hi hj
    have hosc (l : Q.Index) (hl : x ∈ Q.patch l) :
        ‖a (Q.tag l) x - a (Q.tag l) (p l)‖ ≤ (8 * K) * B := by
      have h := Q.bound l _ (ha _) (hn.1 _) x (p l) hl (hp l)
      nlinarith [hdef l _ (hp l)]
    have hh := phase_overlap_bound (A := 8 * K) (D := 2 * K)
      (hne i) (hne j) (hn.1 _ _ (Q.inside i (hp i))) (hn.1 _ _ (Q.inside j (hp j)))
      (ht _ _ x (Q.inside i hi) (Q.inside j hj))
      (hdef i _ (hp i)) (hdef j _ (hp j)) (hosc i hi)
      (by rw [norm_sub_rev]; exact hosc j hj)
      (hδ _ _ x (Q.inside i hi) (Q.inside j hj))
    rw [show (1 + 2 * (8 * K) + 2 * (2 * K)) = 1 + 20 * K by ring] at hh
    exact hh
  have tu : Unitary Q.patch (Q.pull t) :=
    fun i j x hi hj => ht _ _ x (Q.inside i hi) (Q.inside j hj)
  obtain ⟨_,u,hu,e⟩ := gauge_two tu
  exact ⟨by positivity,u,hu,fun i j x hi hj =>
    (e i j x hi hj).trans (by nlinarith)⟩

end Refinement

end ANNS.ChapterIII.UedaEstimate
