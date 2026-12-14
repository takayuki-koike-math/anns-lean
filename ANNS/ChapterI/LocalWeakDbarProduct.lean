module

public import ANNS.ChapterI.LocalWeakTestProducts

/-! # Weak d-bar product rule for locally smooth coefficients

The identity is proved from compact test integrals. Smoothness is needed
only on the open domain, and both function and weak derivative are locally
L2. This is the analytic product rule needed for nonconstant frame changes.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory
open scoped SchwartzMap ContDiff

namespace ANNS.LocalWeakWirtinger
open WeakWirtinger

theorem HasDbarOn.congr {n : ℕ} {Ω : Set (Space n)} (hΩ : MeasurableSet Ω)
    {f g f' g' : Space n → ℂ} {j : Fin n} (hw : HasDbarOn Ω f g j)
    (hf : f=ᵐ[volume.restrict Ω] f') (hg : g=ᵐ[volume.restrict Ω] g') :
    HasDbarOn Ω f' g' j := by
  intro φ hc hs
  rw [← integral_test_congr hΩ hg _ hs,
    ← integral_test_congr hΩ hf _ ((dbar_tsupport j φ).trans hs)]
  exact hw φ hc hs

theorem HasDbarOn.mul {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {a f g : Space n → ℂ} (ha : ContDiffOn ℝ ∞ a Ω)
    (hf : LocalLp.On f 2 volume Ω) (hg : LocalLp.On g 2 volume Ω)
    {j : Fin n} (hw : HasDbarOn Ω f g j) :
    HasDbarOn Ω (fun x ↦ a x*f x)
      (fun x ↦ LocalConvolution.dbar j a x*f x+a x*g x) j := by
  intro φ hc hs
  have hdc : HasCompactSupport (WirtingerEnergy.dbar j φ : Space n → ℂ) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (dbar_tsupport j φ)
  have hds := (dbar_tsupport j φ).trans hs
  have h₁ := coefficient_test_integrable hf (dbar_contDiffOn hΩ ha j).continuousOn φ hc hs
  have h₂ := coefficient_test_integrable hg ha.continuousOn φ hc hs
  have h₃ := coefficient_test_integrable hf ha.continuousOn (WirtingerEnergy.dbar j φ) hdc hds
  have he : (∫ x,φ x*a x*g x)=
      -((∫ x,φ x*LocalConvolution.dbar j a x*f x)+(∫ x,WirtingerEnergy.dbar j φ x*a x*f x)) := by
    calc
      _ = ∫ x,productTest hΩ ha φ hc hs x • g x := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp only [productTest_apply,smul_eq_mul]
        ring
      _ = -∫ x,WirtingerEnergy.dbar j (productTest hΩ ha φ hc hs) x • f x :=
        hw _ (productTest_compact hΩ ha φ hc hs) ((productTest_tsupport hΩ ha φ hc hs).trans hs)
      _ = -(∫ x,(φ x*LocalConvolution.dbar j a x*f x+
          WirtingerEnergy.dbar j φ x*a x*f x)) := by
        congr 1
        apply integral_congr_ae
        filter_upwards [] with x
        rw [productTest_dbar]
        simp only [smul_eq_mul]
        ring
      _ = _ := by rw [integral_add h₁ h₃]
  change (∫ x,φ x*(LocalConvolution.dbar j a x*f x+a x*g x))=
    -(∫ x,WirtingerEnergy.dbar j φ x*(a x*f x))
  simp_rw [mul_add,← mul_assoc]
  rw [integral_add h₁ h₂,he]
  ring

theorem test_integrable {n : ℕ} {Ω : Set (Space n)} {f : Space n → ℂ}
    (hf : LocalLp.On f 2 volume Ω) (φ : 𝓢(Space n,ℂ))
    (hc : HasCompactSupport (φ : Space n → ℂ))
    (hs : tsupport (φ : Space n → ℂ) ⊆ Ω) : Integrable (fun x ↦ φ x*f x) := by
  simpa only [mul_one] using coefficient_test_integrable hf
    (a := fun _ ↦ (1 : ℂ)) continuousOn_const φ hc hs

theorem HasDbarOn.add {n : ℕ} {Ω : Set (Space n)} {f g f' g' : Space n → ℂ}
    (hf : LocalLp.On f 2 volume Ω) (hg : LocalLp.On g 2 volume Ω)
    (hf' : LocalLp.On f' 2 volume Ω) (hg' : LocalLp.On g' 2 volume Ω)
    {j : Fin n} (hw : HasDbarOn Ω f g j) (hw' : HasDbarOn Ω f' g' j) :
    HasDbarOn Ω (f+f') (g+g') j := by
  intro φ hc hs
  have hdc : HasCompactSupport (WirtingerEnergy.dbar j φ : Space n → ℂ) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (dbar_tsupport j φ)
  have hds := (dbar_tsupport j φ).trans hs
  simp only [Pi.add_apply,smul_eq_mul,mul_add,
    integral_add (test_integrable hg φ hc hs) (test_integrable hg' φ hc hs),
    integral_add (test_integrable hf _ hdc hds) (test_integrable hf' _ hdc hds)]
  have h := hw φ hc hs
  have h' := hw' φ hc hs
  simp only [smul_eq_mul] at h h'
  rw [h,h']
  ring

theorem hasDbarOn_finset_sum {n : ℕ} {Ω : Set (Space n)} {ι : Type*}
    (s : Finset ι) (f g : ι → Space n → ℂ)
    (hf : ∀ i ∈ s,LocalLp.On (f i) 2 volume Ω)
    (hg : ∀ i ∈ s,LocalLp.On (g i) 2 volume Ω) (j : Fin n)
    (hw : ∀ i ∈ s,HasDbarOn Ω (f i) (g i) j) :
    HasDbarOn Ω (∑ i ∈ s,f i) (∑ i ∈ s,g i) j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HasDbarOn]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact HasDbarOn.add (hf i (Finset.mem_insert_self i s)) (hg i (Finset.mem_insert_self i s))
      (LocalLp.on_finset_sum s f (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)))
      (LocalLp.on_finset_sum s g (fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)))
      (hw i (Finset.mem_insert_self i s))
      (ih (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
        (fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))
        (fun k hk ↦ hw k (Finset.mem_insert_of_mem hk)))

end ANNS.LocalWeakWirtinger
