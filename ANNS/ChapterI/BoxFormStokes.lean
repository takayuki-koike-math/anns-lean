module

public import ANNS.ChapterI.ExteriorTestDerivative
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-! # Stokes for actual differential forms on a box in every dimension

The alternating face signs are matched to the existing Bochner divergence
theorem. Smoothness is needed only on an open neighborhood of the closed box.
No integral identity or integrability assumption is supplied by the caller.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory Topology
open scoped ContDiff

namespace ANNS.BoxFormStokes

variable (n : ℕ)
abbrev Model := Fin (n+1) → ℝ
abbrev Form := Model n [⋀^Fin n]→L[ℝ] ℂ

def frame (i : Fin (n+1)) : Model n := Pi.single i 1

def faceCoefficient (i : Fin (n+1)) : Form n →L[ℂ] ℂ :=
  ((-1 : ℤ)^i.val) • ExteriorPairing.evaluate (i.removeNth (frame n))

theorem extDeriv_coefficient (η : Model n → Form n) (x : Model n) :
    extDeriv η x (frame n)=∑ i,faceCoefficient n i (fderiv ℝ η x (frame n i)) := by
  rw [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rfl

def boundaryIntegral (η : Model n → Form n) (a b : Model n) : ℂ :=
  ∑ i : Fin (n+1),
    ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),faceCoefficient n i (η (i.insertNth (b i) x)))-
      ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),faceCoefficient n i (η (i.insertNth (a i) x)))

theorem stokes (η : Model n → Form n) {U : Set (Model n)} (hU : IsOpen U)
    (hη : ContDiffOn ℝ ∞ η U) (a b : Model n) (hab : a ≤ b) (hbox : Icc a b ⊆ U) :
    (∫ x in Icc a b,extDeriv η x (frame n))=boundaryIntegral n η a b := by
  have hd (x : Model n) (hx : x ∈ U) : DifferentiableAt ℝ η x :=
    (hη.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
  have hfd := hη.continuousOn_fderiv_of_isOpen hU (by simp)
  have hcont : ContinuousOn (fun x ↦ ∑ i,faceCoefficient n i (fderiv ℝ η x (frame n i))) U := by
    apply continuousOn_finsetSum
    intro i _
    exact (faceCoefficient n i).continuous.comp_continuousOn (hfd.clm_apply continuousOn_const)
  simp_rw [extDeriv_coefficient]
  apply integral_divergence_of_hasFDerivAt_off_countable' a b hab
    (fun i x ↦ faceCoefficient n i (η x))
    (fun i x ↦ (faceCoefficient n i).restrictScalars ℝ ∘L fderiv ℝ η x) ∅ (countable_empty) _ _
    ((hcont.mono hbox).integrableOn_compact isCompact_Icc)
  · intro i
    exact (faceCoefficient n i).continuous.comp_continuousOn (hη.continuousOn.mono hbox)
  · intro x hx i
    have hxi : x ∈ Icc a b := ⟨fun j ↦ (hx.1 j (mem_univ j)).1.le,
      fun j ↦ (hx.1 j (mem_univ j)).2.le⟩
    exact (faceCoefficient n i).restrictScalars ℝ |>.hasFDerivAt.comp x (hd x (hbox hxi)).hasFDerivAt

theorem stokes_global (η : Model n → Form n) (hη : ContDiff ℝ ∞ η)
    (a b : Model n) (hab : a ≤ b) :
    (∫ x in Icc a b,extDeriv η x (frame n))=boundaryIntegral n η a b :=
  stokes n η isOpen_univ hη.contDiffOn a b hab (subset_univ _)

end ANNS.BoxFormStokes
