module

public import ANNS.ChapterI.LocalDbarContinuousData
public import ANNS.ChapterI.LocallyLpOperations

/-! # Local weak regularity with variable matrix connection terms

For D_j f = dbar_j f + Gamma_j(x) f, continuous matrix coefficients and
locally L2 data D_j f imply local H1 representatives of every component.
The lower-order matrix term is proved locally L2. This treats arbitrary
finite rank and variable connection matrices, not general variable principal
symbols of higher-order elliptic operators.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory TemperedDistribution
open scoped SchwartzMap

namespace ANNS.LocalCovariantDbar
open WeakWirtinger LocalWeakWirtinger

def coefficientTerm {n r : ℕ} (Γ : Space n → Matrix (Fin r) (Fin r) ℂ)
    (f : Fin r → Space n → ℂ) (a : Fin r) (x : Space n) : ℂ :=
  ∑ b,Γ x a b*f b x

def HasDerivativeOn {n r : ℕ} (Ω : Set (Space n))
    (Γ : Space n → Matrix (Fin r) (Fin r) ℂ)
    (f h : Fin r → Space n → ℂ) (j : Fin n) : Prop :=
  ∀ a,HasDbarOn Ω (f a) (fun x ↦ h a x-coefficientTerm Γ f a x) j

theorem coefficient_localLp {n r : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    (Γ : Space n → Matrix (Fin r) (Fin r) ℂ) (f : Fin r → Space n → ℂ)
    (hΓ : ∀ a b,ContinuousOn (fun x ↦ Γ x a b) Ω)
    (hf : ∀ a,LocalLp.On (f a) 2 volume Ω) (a : Fin r) :
    LocalLp.On (coefficientTerm Γ f a) 2 volume Ω :=
  LocalLp.on_matrix Γ f hΩ hΓ hf a

theorem corrected_localLp {n r : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    (Γ : Space n → Matrix (Fin r) (Fin r) ℂ) (f h : Fin r → Space n → ℂ)
    (hΓ : ∀ a b,ContinuousOn (fun x ↦ Γ x a b) Ω)
    (hf : ∀ a,LocalLp.On (f a) 2 volume Ω)
    (hh : ∀ a,LocalLp.On (h a) 2 volume Ω) (a : Fin r) :
    LocalLp.On (fun x ↦ h a x-coefficientTerm Γ f a x) 2 volume Ω := by
  have he : (fun x ↦ h a x-coefficientTerm Γ f a x)=h a+(-1 : ℂ) • coefficientTerm Γ f a := by
    funext x
    simp [sub_eq_add_neg]
  rw [he]
  exact (hh a).add ((coefficient_localLp hΩ Γ f hΓ hf a).const_smul (-1))

theorem exists_h1_on {n r : ℕ} {Ω U : Set (Space n)}
    (hΩ : IsOpen Ω) (hU : MeasurableSet U) (hK : IsCompact (closure U))
    (hUΩ : closure U ⊆ Ω)
    (Γ : Fin n → Space n → Matrix (Fin r) (Fin r) ℂ)
    (f : Fin r → Space n → ℂ) (h : Fin n → Fin r → Space n → ℂ)
    (hΓ : ∀ j a b,ContinuousOn (fun x ↦ Γ j x a b) Ω)
    (hf : ∀ a,LocalLp.On (f a) 2 volume Ω)
    (hh : ∀ j a,LocalLp.On (h j a) 2 volume Ω)
    (hw : ∀ j,HasDerivativeOn Ω (Γ j) f (h j) j) (a : Fin r) :
    ∃ u : Lp ℂ 2 (volume : Measure (Space n)),
      MemSobolev 1 2 (Lp.toTemperedDistributionCLM ℂ volume 2 u) ∧
        (u : Space n → ℂ)=ᵐ[volume.restrict U] f a :=
  LocalWeakWirtinger.exists_h1_on hΩ hU hK hUΩ (hf a)
    (fun j x ↦ h j a x-coefficientTerm (Γ j) f a x)
    (fun j ↦ corrected_localLp hΩ (Γ j) f (h j) (hΓ j) hf (hh j) a)
    (fun j ↦ hw j a)

theorem local_del_l2 {n r : ℕ} {Ω U : Set (Space n)}
    (hΩ : IsOpen Ω) (hU : MeasurableSet U) (hK : IsCompact (closure U))
    (hUΩ : closure U ⊆ Ω)
    (Γ : Fin n → Space n → Matrix (Fin r) (Fin r) ℂ)
    (f : Fin r → Space n → ℂ) (h : Fin n → Fin r → Space n → ℂ)
    (hΓ : ∀ j a b,ContinuousOn (fun x ↦ Γ j x a b) Ω)
    (hf : ∀ a,LocalLp.On (f a) 2 volume Ω)
    (hh : ∀ j a,LocalLp.On (h j a) 2 volume Ω)
    (hw : ∀ j,HasDerivativeOn Ω (Γ j) f (h j) j) (a : Fin r) (j : Fin n) :
    ∃ v : Space n → ℂ,MemLp v 2 (volume.restrict U) ∧ HasDelOn U (f a) v j := by
  obtain ⟨u,hu,he⟩ := exists_h1_on hΩ hU hK hUΩ Γ f h hΓ hf hh hw a
  exact h1_del_on hU u hu he j

end ANNS.LocalCovariantDbar
