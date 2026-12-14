module

public import ANNS.ChapterI.LocalConnectionBootstrap
public import ANNS.ChapterI.LocalConnectionGauge

/-! # Smooth weak regularity under constructed connection frame changes -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory
open scoped ContDiff

namespace ANNS.LocalCovariantDbar
open WeakWirtinger LocalWeakWirtinger

theorem coefficientTerm_smooth {n r : ℕ} {Ω : Set (Space n)}
    (A : Space n → Matrix (Fin r) (Fin r) ℂ) (f : Fin r → Space n → ℂ)
    (hA : ∀ a b,ContDiffOn ℝ ∞ (fun x ↦ A x a b) Ω)
    (hf : ∀ a,ContDiffOn ℝ ∞ (f a) Ω) (a : Fin r) :
    ContDiffOn ℝ ∞ (coefficientTerm A f a) Ω :=
  ContDiffOn.sum (fun b _ ↦ (hA a b).mul (hf b))

theorem transformedConnection_smooth {n r : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    (A B Γ : Space n → Matrix (Fin r) (Fin r) ℂ) (j : Fin n)
    (hA : ∀ a b,ContDiffOn ℝ ∞ (fun x ↦ A x a b) Ω)
    (hB : ∀ a b,ContDiffOn ℝ ∞ (fun x ↦ B x a b) Ω)
    (hΓ : ∀ a b,ContDiffOn ℝ ∞ (fun x ↦ Γ x a b) Ω) (a b : Fin r) :
    ContDiffOn ℝ ∞ (fun x ↦ transformedConnection A B Γ j x a b) Ω := by
  simp only [transformedConnection,Matrix.mul_apply,Matrix.sub_apply,coefficientDbar]
  apply ContDiffOn.sum
  intro k _
  apply ContDiffOn.mul _ (hB k b)
  apply ContDiffOn.sub _ (dbar_contDiffOn hΩ (hA a k) j)
  exact ContDiffOn.sum (fun l _ ↦ (hA a l).mul (hΓ l k))

theorem transformed_smooth_representatives {n r : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    (A B : Space n → Matrix (Fin r) (Fin r) ℂ)
    (Γ : Fin n → Space n → Matrix (Fin r) (Fin r) ℂ)
    (hA : ∀ a b,ContDiffOn ℝ ∞ (fun x ↦ A x a b) Ω)
    (hB : ∀ a b,ContDiffOn ℝ ∞ (fun x ↦ B x a b) Ω)
    (hΓ : ∀ j a b,ContDiffOn ℝ ∞ (fun x ↦ Γ j x a b) Ω)
    (hBA : ∀ x ∈ Ω,B x*A x=1)
    (f : Fin r → Space n → ℂ) (h : Fin n → Fin r → Space n → ℂ)
    (hf : ∀ a,LocalLp.On (f a) 2 volume Ω)
    (hh : ∀ j a,ContDiffOn ℝ ∞ (h j a) Ω)
    (hw : ∀ j,HasDerivativeOn Ω (Γ j) f (h j) j) :
    ∃ v : Fin r → Space n → ℂ,∀ a,ContDiffOn ℝ ∞ (v a) Ω ∧
      v a=ᵐ[volume.restrict Ω] coefficientTerm A f a := by
  have hhL (j : Fin n) (a : Fin r) : LocalLp.On (h j a) 2 volume Ω :=
    LocalLp.continuousOn volume 2 hΩ (hh j a).continuousOn
  exact smooth_representatives hΩ (fun j ↦ transformedConnection A B (Γ j) j)
    (coefficientTerm A f) (fun j ↦ coefficientTerm A (h j))
    (fun j ↦ transformedConnection_smooth hΩ A B (Γ j) j hA hB (hΓ j))
    (fun a ↦ LocalLp.on_matrix A f hΩ (fun a b ↦ (hA a b).continuousOn) hf a)
    (fun j ↦ coefficientTerm_smooth A (h j) hA (hh j))
    (fun j ↦ weak_connection_transformed hΩ A B (Γ j) hA (fun a b ↦ (hΓ j a b).continuousOn)
      hBA f (h j) hf (hhL j) j (hw j))

end ANNS.LocalCovariantDbar
