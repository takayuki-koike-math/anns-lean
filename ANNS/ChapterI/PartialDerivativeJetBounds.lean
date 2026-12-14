module

public import ANNS.ChapterI.CompactJetBounds
public import ANNS.ChapterI.MultiIndexPartials

/-! # A coordinate derivative loses exactly its order in jet estimates

Repeated evaluation of actual Frechet derivatives gives the bound. This
works on open sets, so it applies to chart coefficients without extensions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology
open scoped ContDiff

namespace ANNS.SmoothPartials

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f U)

include hU hf in
theorem norm_jet_word (w : List E) (q : ℕ) {x : E} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ q (word w f) x‖ ≤
      (w.map (fun v ↦ ‖v‖)).prod * ‖iteratedFDeriv ℝ (q+w.length) f x‖ := by
  induction w generalizing q with
  | nil => simp only [word,List.map_nil,List.prod_nil,List.length_nil,Nat.add_zero,one_mul,le_refl]
  | cons v w ih =>
    have hs : ContDiffOn ℝ ∞ (fderiv ℝ (word w f)) U :=
      (contDiffOn_word hU hf w).fderiv_of_isOpen hU (by simp)
    have H := norm_iteratedFDeriv_clm_apply_const (hs.contDiffAt (hU.mem_nhds hx))
      (n := q) (c := v) (by simp)
    rw [norm_iteratedFDeriv_fderiv] at H
    calc
      _ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (q+1) (word w f) x‖ := H
      _ ≤ ‖v‖ * ((w.map (fun u ↦ ‖u‖)).prod * ‖iteratedFDeriv ℝ (q+1+w.length) f x‖) :=
        mul_le_mul_of_nonneg_left (ih (q+1)) (norm_nonneg _)
      _ = _ := by
        simp only [List.map_cons,List.prod_cons,List.length_cons]
        rw [show q+1+w.length=q+(w.length+1) from by omega,mul_assoc]

include hU hf in
theorem norm_jet_partial {n m : ℕ} (b : Fin n → E) (α : MultiIndex n m) (q : ℕ)
    {x : E} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ q (coordinatePartial b α f) x‖ ≤
      (((canonicalWord α).map b).map (fun v ↦ ‖v‖)).prod * ‖iteratedFDeriv ℝ (q+m) f x‖ := by
  have hw : ((canonicalWord α).map b).length=m := by rw [List.length_map,canonicalWord_length]
  exact (norm_jet_word hU hf ((canonicalWord α).map b) q hx).trans_eq
    (congrArg (fun l : ℕ ↦ (((canonicalWord α).map b).map (fun v ↦ ‖v‖)).prod *
      ‖iteratedFDeriv ℝ (q+l) f x‖) hw)

end ANNS.SmoothPartials
