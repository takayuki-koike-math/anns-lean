module

public import ANNS.ChapterIII.MeshAffine

/-! # Quantitative contraction on every simplex still touching an unsafe vertex -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}

namespace Adaptive

open Nested CWBridge Descent

variable {T U : Triangulation X X} {x y : X} {s t r : Finset X} {G : Set (Set X)}
    {σ τ : Finset (Finset X)} {w z : Finset X → ℝ}


def rate (k : ℕ) : ℝ := (k : ℝ) / ((k : ℝ)+1)

theorem rate_pos (k : ℕ) : 0 ≤ rate k := by unfold rate; positivity

theorem rate_lt (k : ℕ) : rate k < 1 :=
  (div_lt_one (by positivity)).mpr (lt_add_one _)

theorem reduced {d y : ℝ} (hd : 0 ≤ d) {m k : ℕ} (hm : 0 < m) (hk : m ≤ k)
    (he : (m : ℝ) * y ≤ (m : ℝ) * d - d) : y ≤ rate k * d := by
  have ha : 0 < (m : ℝ) := by exact_mod_cast hm
  have hb : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  apply le_of_mul_le_mul_left _ ha
  apply he.trans
  rw [rate,div_mul_eq_mul_div,← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hb hd]

omit [TopologicalSpace X] in
theorem small_sum {d : ℝ} (f : X → ℝ) (hu : ∀ j ∈ t, f j ≤ d)
    {i : X} (hi : i ∈ t) (hf : f i ≤ 0) :
    ∑ j ∈ t, f j ≤ (t.card : ℝ) * d - d := by
  calc
    _ ≤ ∑ j ∈ t, (d - if j = i then d else 0) := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases e : j = i
      · simpa [e] using hf
      simpa [e] using hu j hj
    _ = _ := by simp [Finset.sum_sub_distrib,hi]

variable [Nonempty X] {f : X → ℝ} {d : ℝ} {k : ℕ}

theorem Interpolates.contract (h : Interpolates T f)
    (ha : Anchored T) (hs : s ∈ T.complex.faces) (ht : t ∈ T.complex.faces)
    (hl : s ⊆ t) (hd : 0 ≤ d) (ho : Osc f t d) (hk : t.card ≤ k) :
    f (mark T t) - f (mark T s) ≤ rate k * d ∧
      f (mark T s) - f (mark T t) ≤ rate k * d := by
  have hm : mark T s ∈ patch T t := closedFace_mono hl (mark_carried T hs).1
  obtain ⟨u,hu,v,hv,h₁,h₂⟩ := h.bounds ht hm
  have hp := Finset.card_pos.mpr (T.complex.isRelLowerSet_faces ht).1
  constructor
  · apply reduced hd hp hk
    have hx := small_sum (t := t) (d := d) (fun j => f j - f (mark T s))
      (fun j hj => h.diff ht ho (ha.closed ht hj) hm) hu (sub_nonpos.mpr h₁)
    simpa only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,h.average ht,mul_sub] using hx
  apply reduced hd hp hk
  have hx := small_sum (t := t) (d := d) (fun j => f (mark T s) - f j)
    (fun j hj => h.diff ht ho hm (ha.closed ht hj)) hv (sub_nonpos.mpr h₂)
  simpa only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,h.average ht,mul_sub] using hx

theorem Interpolates.chain (h : Interpolates T f) (ha : Anchored T)
    (hc : Chain σ) (hs : s ∈ T.complex.faces) (hl : ∀ t ∈ σ, t ⊆ s)
    (hd : 0 ≤ d) (ho : Osc f s d) (hk : s.card ≤ k) :
    Osc f (σ.image (mark T)) (rate k * d) := by
  have hm := fun t ht => (T.complex.isRelLowerSet_faces hs).2 (hl t ht) (hc.ne _ ht)
  have hb {u v : Finset X} (hu : u ∈ σ) (hv : v ∈ σ) (e : u ⊆ v) :=
    h.contract ha (hm u hu) (hm v hv) e hd
      (fun _ hi _ hj => ho _ (hl v hv hi) _ (hl v hv hj)) ((Finset.card_le_card (hl v hv)).trans hk)
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  exact (hc.cmp _ hu _ hv).elim (fun e => (hb hu hv e).2) (fun e => (hb hv hu e).1)

end Adaptive
end ANNS.ChapterIII.Triangulations
