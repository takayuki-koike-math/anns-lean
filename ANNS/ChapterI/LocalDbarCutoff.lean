module

public import ANNS.ChapterI.LocalL2Extension

/-! # I.8.39: derive the cutoff distribution equation from local data

Local weak integral identities and local L2 representatives imply the
cutoff-weighted distribution equation. The equation needed by the global
Sobolev argument is thus proved from the local data.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory TemperedDistribution
open scoped SchwartzMap

namespace ANNS.LocalWeakWirtinger
open WeakWirtinger LocalL2Extension DistributionCutoffs

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem weighted_equation {n : ℕ} {U : Set (Space n)} (hU : MeasurableSet U)
    {f g : Space n → F} (hf : MemLp f 2 (volume.restrict U))
    (hg : MemLp g 2 (volume.restrict U)) (j : Fin n) (hw : HasDbarOn U f g j)
    (a : 𝓢(Space n,ℂ)) (ha : HasCompactSupport (a : Space n → ℂ))
    (hs : tsupport (a : Space n → ℂ) ⊆ U) :
    smulLeftCLM F a (WirtingerSobolev.dbar j
      (Lp.toTemperedDistributionCLM F volume 2 (zeroLp hU hf)))=
    Lp.toTemperedDistributionCLM F volume 2 (lp volume a (zeroLp hU hg)) := by
  rw [lp_distribution]
  ext φ
  simp only [smulLeftCLM_apply_apply,dbar_test,Lp.toTemperedDistributionCLM_apply,
    Lp.toTemperedDistribution_apply]
  have hψ := (product_tsupport a φ).trans hs
  rw [integral_test hU hf _ ((dbar_tsupport j _).trans hψ),integral_test hU hg _ hψ]
  exact (hw _ (product_compact a φ ha) hψ).symm

theorem local_cutoff_h1 {n : ℕ} {U : Set (Space n)} (hU : MeasurableSet U)
    {f : Space n → F} (hf : MemLp f 2 (volume.restrict U))
    (g : Fin n → Space n → F) (hg : ∀ j,MemLp (g j) 2 (volume.restrict U))
    (hw : ∀ j,HasDbarOn U f (g j) j)
    (a : 𝓢(Space n,ℂ)) (ha : HasCompactSupport (a : Space n → ℂ))
    (hs : tsupport (a : Space n → ℂ) ⊆ U) :
    MemSobolev 1 2 (Lp.toTemperedDistributionCLM F volume 2 (lp volume a (zeroLp hU hf))) :=
  CutoffWirtinger.cutoff_h1 a (zeroLp hU hf) (fun j ↦ lp volume a (zeroLp hU (hg j)))
    (fun j ↦ weighted_equation hU hf (hg j) j (hw j) a ha hs)

theorem local_h1_representative {n : ℕ} {U V : Set (Space n)}
    (hU : MeasurableSet U) (hV : MeasurableSet V) (hVU : V ⊆ U)
    {f : Space n → F} (hf : MemLp f 2 (volume.restrict U))
    (g : Fin n → Space n → F) (hg : ∀ j,MemLp (g j) 2 (volume.restrict U))
    (hw : ∀ j,HasDbarOn U f (g j) j)
    (a : 𝓢(Space n,ℂ)) (ha : HasCompactSupport (a : Space n → ℂ))
    (hs : tsupport (a : Space n → ℂ) ⊆ U) (h1 : ∀ x ∈ V,a x=1) :
    ∃ u : Lp F 2 (volume : Measure (Space n)),
      MemSobolev 1 2 (Lp.toTemperedDistributionCLM F volume 2 u) ∧
        (u : Space n → F)=ᵐ[volume.restrict V] f := by
  refine ⟨lp volume a (zeroLp hU hf),local_cutoff_h1 hU hf g hg hw a ha hs,?_⟩
  exact (lp_agrees_on volume a _ hV h1).trans
    (ae_mono (Measure.restrict_mono_set volume hVU) (zeroLp_agrees hU hf))

end ANNS.LocalWeakWirtinger
