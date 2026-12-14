module

public import ANNS.ChapterI.SmoothCoordinateSeminorms

/-! # Smooth Schwarz symmetry and ordered partial derivatives

Repeated directional derivatives are invariant under permutations of their
directions. The proof uses C-infinity regularity on the actual open domain,
not the stronger analyticity assumption of mathlib's power-series theorem.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology
open scoped ContDiff

namespace ANNS.SmoothPartials

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Apply the listed directional derivatives, with the first direction outermost. -/
def word : List E → (E → F) → E → F
  | [], f => f
  | v :: w, f => fun x ↦ fderiv ℝ (word w f) x v

theorem contDiffOn_word {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f U) (w : List E) : ContDiffOn ℝ ∞ (word w f) U := by
  induction w with
  | nil => exact hf
  | cons v w ih => exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

theorem word_swap {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f U) (v z : E) (w : List E) :
    EqOn (word (v :: z :: w) f) (word (z :: v :: w) f) U := by
  intro x hx
  have hg := contDiffOn_word hU hf w
  have hd : DifferentiableAt ℝ (fderiv ℝ (word w f)) x :=
    ((hg.fderiv_of_isOpen (m := ∞) hU (by simp)) x hx).contDiffAt (hU.mem_nhds hx)
      |>.differentiableAt (by simp)
  change fderiv ℝ (fun y ↦ fderiv ℝ (word w f) y z) x v =
    fderiv ℝ (fun y ↦ fderiv ℝ (word w f) y v) x z
  rw [fderiv_clm_apply hd (differentiableAt_const z),
    fderiv_clm_apply hd (differentiableAt_const v)]
  simpa using
    ((hg x hx).contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp) v z

/-- Arbitrary permutations of smooth directional derivatives commute on an open set. -/
theorem word_perm {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f U) {v w : List E} (h : v.Perm w) :
    EqOn (word v f) (word w f) U := by
  induction h with
  | nil => exact fun _ _ ↦ rfl
  | cons a h ih =>
    intro x hx
    change fderiv ℝ _ x a = fderiv ℝ _ x a
    refine congrArg (fun A : E →L[ℝ] F ↦ A a) (Filter.EventuallyEq.fderiv_eq ?_)
    filter_upwards [hU.mem_nhds hx] with y hy using ih hy
  | swap a b l => exact word_swap hU hf b a l
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The recursive directional derivative equals evaluation of the iterated Fréchet derivative. -/
theorem word_ofFn {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f U) (m : ℕ) (v : Fin m → E) :
    EqOn (word (List.ofFn v) f) (fun x ↦ iteratedFDeriv ℝ m f x v) U := by
  induction m with
  | zero => intro x hx; simp [word, List.ofFn_zero, iteratedFDeriv_zero_apply]
  | succ m ih =>
    intro x hx
    rw [List.ofFn_succ]
    change fderiv ℝ (word (List.ofFn (Fin.tail v)) f) x (v 0) = _
    have heq : word (List.ofFn (Fin.tail v)) f =ᶠ[𝓝 x]
        (fun y ↦ iteratedFDeriv ℝ m f y (Fin.tail v)) :=
      Filter.mem_of_superset (hU.mem_nhds hx) (fun y hy ↦ ih (Fin.tail v) hy)
    rw [heq.fderiv_eq]
    symm
    apply DifferentiableAt.iteratedFDeriv_succ_apply_left'
    have hd := (hf.differentiableOn_iteratedFDerivWithin
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)) hU.uniqueDiffOn x hx).differentiableAt
      (hU.mem_nhds hx)
    apply hd.congr_of_eventuallyEq
    exact Filter.mem_of_superset (hU.mem_nhds hx)
      (fun y hy ↦ (iteratedFDerivWithin_of_isOpen m hU hy).symm)

/-- Higher real derivatives of smooth functions on an open set are symmetric. -/
theorem iteratedFDeriv_comp_perm {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f U) {m : ℕ} (v : Fin m → E) (σ : Equiv.Perm (Fin m))
    {x : E} (hx : x ∈ U) :
    iteratedFDeriv ℝ m f x (v ∘ σ) = iteratedFDeriv ℝ m f x v := by
  exact (word_ofFn hU hf m (v ∘ σ) hx).symm.trans
    ((word_perm hU hf (σ.ofFn_comp_perm v) hx).trans (word_ofFn hU hf m v hx))

theorem iteratedFDerivWithin_comp_perm {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f U) {m : ℕ} (v : Fin m → E) (σ : Equiv.Perm (Fin m))
    {x : E} (hx : x ∈ U) :
    iteratedFDerivWithin ℝ m f U x (v ∘ σ) = iteratedFDerivWithin ℝ m f U x v := by
  rw [iteratedFDerivWithin_of_isOpen m hU hx]
  exact iteratedFDeriv_comp_perm hU hf v σ hx

end ANNS.SmoothPartials
