module

public import ANNS.ChapterI.LocalWeakDbarProduct
public import ANNS.ChapterI.LocalCovariantDbar

/-! # Weak connection equations under smooth changes of frame

The coefficient change is the actual matrix identity
`dbar A + Lambda A = A Gamma` on the open overlap. From this identity,
the weak equation in the new frame is proved by compact tests, with no
global extension or growth assumption on the transition matrix.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory
open scoped SchwartzMap ContDiff

namespace ANNS.LocalCovariantDbar
open WeakWirtinger LocalWeakWirtinger

theorem HasDerivativeOn.congr {n r : ℕ} {Ω : Set (Space n)} (hΩ : MeasurableSet Ω)
    (Γ : Space n → Matrix (Fin r) (Fin r) ℂ)
    {f h f' h' : Fin r → Space n → ℂ} {j : Fin n} (hw : HasDerivativeOn Ω Γ f h j)
    (hf : ∀ a,EqOn (f a) (f' a) Ω) (hh : ∀ a,EqOn (h a) (h' a) Ω) :
    HasDerivativeOn Ω Γ f' h' j := by
  intro a
  apply (hw a).congr hΩ
  · exact ae_restrict_of_forall_mem hΩ (fun x hx ↦ hf a hx)
  · apply ae_restrict_of_forall_mem hΩ
    intro x hx
    simp only [hh a hx,coefficientTerm,hf _ hx]

def coefficientDbar {n r : ℕ} (j : Fin n) (A : Space n → Matrix (Fin r) (Fin r) ℂ) :
    Space n → Matrix (Fin r) (Fin r) ℂ :=
  fun x a b ↦ LocalConvolution.dbar j (fun y ↦ A y a b) x

theorem coefficientTerm_comp {n r : ℕ} (A B : Space n → Matrix (Fin r) (Fin r) ℂ)
    (f : Fin r → Space n → ℂ) (a : Fin r) (x : Space n) :
    coefficientTerm A (coefficientTerm B f) a x=coefficientTerm (fun y ↦ A y*B y) f a x := by
  simp only [coefficientTerm,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem coefficientTerm_sub {n r : ℕ} (A : Space n → Matrix (Fin r) (Fin r) ℂ)
    (f g : Fin r → Space n → ℂ) (a : Fin r) (x : Space n) :
    coefficientTerm A (f-g) a x=coefficientTerm A f a x-coefficientTerm A g a x := by
  simp only [coefficientTerm,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem weak_matrix_product {n r : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    (A : Space n → Matrix (Fin r) (Fin r) ℂ) (hA : ∀ a b,ContDiffOn ℝ ∞ (fun x ↦ A x a b) Ω)
    (f g : Fin r → Space n → ℂ) (hf : ∀ b,LocalLp.On (f b) 2 volume Ω)
    (hg : ∀ b,LocalLp.On (g b) 2 volume Ω) (j : Fin n)
    (hw : ∀ b,HasDbarOn Ω (f b) (g b) j) (a : Fin r) :
    HasDbarOn Ω (coefficientTerm A f a)
      (fun x ↦ coefficientTerm (coefficientDbar j A) f a x+coefficientTerm A g a x) j := by
  have hh := hasDbarOn_finset_sum Finset.univ
    (fun b x ↦ A x a b*f b x)
    (fun b x ↦ LocalConvolution.dbar j (fun y ↦ A y a b) x*f b x+A x a b*g b x)
    (fun b _ ↦ (hf b).mul_continuousOn hΩ (hA a b).continuousOn)
    (fun b _ ↦ ((hf b).mul_continuousOn hΩ (dbar_contDiffOn hΩ (hA a b) j).continuousOn).add
      ((hg b).mul_continuousOn hΩ (hA a b).continuousOn))
    j (fun b _ ↦ HasDbarOn.mul hΩ (hA a b) (hf b) (hg b) (hw b))
  have he₁ : (∑ b : Fin r,fun x ↦ A x a b*f b x)=coefficientTerm A f a := by
    funext x
    simp only [Finset.sum_apply,coefficientTerm]
  have he₂ : (∑ b : Fin r,fun x ↦ LocalConvolution.dbar j (fun y ↦ A y a b) x*f b x+A x a b*g b x)=
      (fun x ↦ coefficientTerm (coefficientDbar j A) f a x+coefficientTerm A g a x) := by
    funext x
    simp only [Finset.sum_apply,Finset.sum_add_distrib,coefficientTerm,coefficientDbar]
  rw [he₁,he₂] at hh
  exact hh

theorem weak_connection_frame_change {n r : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    (A Γ Λ : Space n → Matrix (Fin r) (Fin r) ℂ)
    (hA : ∀ a b,ContDiffOn ℝ ∞ (fun x ↦ A x a b) Ω)
    (hΓ : ∀ a b,ContinuousOn (fun x ↦ Γ x a b) Ω)
    (f h : Fin r → Space n → ℂ) (hf : ∀ a,LocalLp.On (f a) 2 volume Ω)
    (hh : ∀ a,LocalLp.On (h a) 2 volume Ω) (j : Fin n)
    (hchange : ∀ x ∈ Ω,coefficientDbar j A x+Λ x*A x=A x*Γ x)
    (hw : HasDerivativeOn Ω Γ f h j) :
    HasDerivativeOn Ω Λ (coefficientTerm A f) (coefficientTerm A h) j := by
  intro a
  have hprod := weak_matrix_product hΩ A hA f (h-coefficientTerm Γ f) hf
    (fun b ↦ corrected_localLp hΩ Γ f h hΓ hf hh b) j hw a
  apply hprod.congr hΩ.measurableSet Filter.EventuallyEq.rfl
  apply ae_restrict_of_forall_mem hΩ.measurableSet
  intro x hx
  change coefficientTerm (coefficientDbar j A) f a x+
    coefficientTerm A (h-coefficientTerm Γ f) a x=
      coefficientTerm A h a x-coefficientTerm Λ (coefficientTerm A f) a x
  rw [coefficientTerm_sub,coefficientTerm_comp,coefficientTerm_comp]
  have he : coefficientTerm (coefficientDbar j A) f a x+
      coefficientTerm (fun y ↦ Λ y*A y) f a x=
        coefficientTerm (fun y ↦ A y*Γ y) f a x := by
    have hm := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ ↦ ∑ b,M a b*f b x) (hchange x hx)
    simpa only [Matrix.add_apply,add_mul,Finset.sum_add_distrib,coefficientTerm] using hm
  linear_combination he

end ANNS.LocalCovariantDbar
