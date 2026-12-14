module

public import ANNS.ChapterI.EllipticVanishing
public import ANNS.ChapterI.SmoothPartialLocality

/-! # Jets converging to zero on a compact carrier

The word calculus keeps differentiability on an open set separate from
L² control on its compact subset. This permits chart changes and cutoff
identities which hold only locally.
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

def diff (w : List (Fin n)) (f : Chart n → ℂ) :=
  word (w.map (Pi.basisFun ℝ (Fin n))) f

theorem diff_nil (f : Chart n → ℂ) : diff [] f = f := rfl

theorem diff_cons (i : Fin n) (w : List (Fin n)) (f : Chart n → ℂ) :
    diff (i::w) f = fun x ↦ fderiv ℝ (diff w f) x (Pi.basisFun ℝ (Fin n) i) := rfl

theorem diff_append (w z : List (Fin n)) (f : Chart n → ℂ) :
    diff (w++z) f = diff w (diff z f) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [List.cons_append,diff_cons,ih,diff_cons]

theorem diff_smooth (hU : IsOpen U) {f : Chart n → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    (w : List (Fin n)) : ContDiffOn ℝ ∞ (diff w f) U :=
  contDiffOn_word hU hf _

theorem diff_congr (hU : IsOpen U) {f g : Chart n → ℂ} (he : EqOn f g U)
    (w : List (Fin n)) : EqOn (diff w f) (diff w g) U :=
  word_congr_on hU he _

structure NullJets (U K : Set (Chart n)) (k : ℕ) (F : ℕ → Chart n → ℂ) : Prop where
  smooth : ∀ t, ContDiffOn ℝ ∞ (F t) U
  small : ∀ w : List (Fin n), w.length ≤ k → Vanishes K (fun t ↦ diff w (F t))

theorem NullJets.value (h : NullJets U K k F) : Vanishes K F := h.small [] (Nat.zero_le _)

theorem NullJets.lower (h : NullJets U K k F) (hl : l ≤ k) : NullJets U K l F :=
  ⟨h.smooth,fun w hw ↦ h.small w (hw.trans hl)⟩

theorem NullJets.congr (h : NullJets U K k F) (hU : IsOpen U) (hs : K ⊆ U)
    (he : ∀ t, EqOn (F t) (G t) U) : NullJets U K k G where
  smooth t := (h.smooth t).congr (he t).symm
  small w hw := (h.small w hw).congr (fun t ↦ (diff_congr hU (he t) w).mono hs)

theorem NullJets.derivative (h : NullJets U K k F) (hU : IsOpen U)
    (w : List (Fin n)) (hw : l + w.length ≤ k) : NullJets U K l (fun t ↦ diff w (F t)) where
  smooth t := diff_smooth hU (h.smooth t) _
  small z hz := by
    simpa only [diff_append] using h.small (z++w) (by simp only [List.length_append]; omega)

theorem NullJets.step (h : NullJets U K (k+1) F) (hU : IsOpen U) (i : Fin n) :
    NullJets U K k (fun t ↦ diff [i] (F t)) := h.derivative hU [i] (by simp)

theorem NullJets.of_succ (hf : ∀ t,ContDiffOn ℝ ∞ (F t) U) (hv : Vanishes K F)
    (hd : ∀ i : Fin n, NullJets U K k (fun t ↦ diff [i] (F t))) :
    NullJets U K (k+1) F where
  smooth := hf
  small w hw := by
    induction w using List.reverseRecOn with
    | nil => exact hv
    | append_singleton w i _ =>
      simp only [List.length_append,List.length_singleton] at hw
      simp only [diff_append]
      exact (hd i).small w (by omega)

theorem NullJets.of_zero (hf : ∀ t, ContDiffOn ℝ ∞ (F t) U) (hv : Vanishes K F) :
    NullJets U K 0 F where
  smooth := hf
  small w hw := by
    have he : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    exact hv

end ANNS.EllipticLocal
