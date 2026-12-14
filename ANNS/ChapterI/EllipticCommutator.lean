module

public import ANNS.ChapterI.EllipticJetAlgebra

/-! # The one-order drop in the cutoff commutator

For an arbitrary coordinate word w the error Dʷ(cF) − cDʷF is small
through order k if F is small through order k + |w| − 1. This also
applies to differentiated variable coefficients.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev

variable {n : ℕ} {K U : Set (Chart n)} {F G : ℕ → Chart n → ℂ}
variable {k l : ℕ}

theorem NullJets.commutator (hf : NullJets U K l F) (hU : IsOpen U) (hs : K ⊆ U)
    (hK : IsCompact K) {c : Chart n → ℂ} (hc : ContDiffOn ℝ ∞ c U)
    (w : List (Fin n)) (hw : k+w.length ≤ l+1) :
    NullJets U K k (fun t x ↦ diff w (fun y ↦ c y * F t y) x - c x * diff w (F t) x) := by
  induction w generalizing k with
  | nil =>
    simp only [diff_nil,sub_self]
    exact NullJets.zero _ _ _
  | cons i w ih =>
    rw [List.length_cons] at hw
    let R := fun t x ↦ diff w (fun y ↦ c y * F t y) x - c x * diff w (F t) x
    have h₁ : NullJets U K (k+1) R := ih (by omega)
    have h₂ : NullJets U K k (fun t ↦ diff w (F t)) := hf.derivative hU w (by omega)
    have h₃ := h₂.mul hU hs hK (diff_smooth hU hc [i])
    refine ((h₁.step hU i).add hU hs h₃).congr hU hs ?_
    intro t x hx
    let a := diff w (fun y ↦ c y * F t y)
    let b := diff w (F t)
    have ha : ContDiffOn ℝ ∞ a U := diff_smooth hU (hc.mul (hf.smooth t)) w
    have hb : ContDiffOn ℝ ∞ b U := h₂.smooth t
    have hh : diff [i] (R t) x = diff [i] a x - diff [i] (fun y ↦ c y*b y) x := by
      change fderiv ℝ (a - (fun y ↦ c y*b y)) x (Pi.basisFun ℝ (Fin n) i) = _
      rw [fderiv_sub ((ha x hx).contDiffAt (hU.mem_nhds hx) |>.differentiableAt (by simp))
        (((hc.mul hb) x hx).contDiffAt (hU.mem_nhds hx) |>.differentiableAt (by simp))]
      rfl
    change diff [i] (R t) x + diff [i] c x * b x = diff [i] a x - c x * diff [i] b x
    rw [hh,derivative_mul hU hc hb i x hx]
    ring

theorem commutator_vanishes (hU : IsOpen U) (hs : K ⊆ U)
    (hK : IsCompact K) {c : Chart n → ℂ} (hc : ContDiffOn ℝ ∞ c U)
    (w : List (Fin n)) (hf : ∀ l : ℕ,l < w.length → NullJets U K l F) :
    Vanishes K (fun t x ↦ diff w (fun y ↦ c y * F t y) x - c x * diff w (F t) x) := by
  cases w with
  | nil =>
    simp only [diff_nil,sub_self]
    exact Vanishes.zero _
  | cons i w =>
    exact ((hf w.length (by simp)).commutator hU hs hK hc (i::w)
      (k := 0) (by simp)).value

end ANNS.EllipticLocal
