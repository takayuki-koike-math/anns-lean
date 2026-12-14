module

public import ANNS.ChapterI.DistributionCutoffs

/-! # I.8.39: local regularity through actual cutoffs

Only the cutoff-weighted d-bar derivatives need L2 representatives. The
product formula proves an H1 cutoff representative, equal to the original
function wherever the cutoff is one. This is the analytic localization
interface; extension of locally L2 data on nested open sets is separate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open TemperedDistribution LineDeriv MeasureTheory
open scoped SchwartzMap

namespace ANNS.CutoffWirtinger
open WeakWirtinger DistributionCutoffs

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem localized_dbar {n : ℕ} (a : 𝓢(Space n,ℂ))
    (u : Lp F 2 (volume : Measure (Space n))) (j : Fin n)
    (g : Lp F 2 (volume : Measure (Space n)))
    (hg : smulLeftCLM F a (WirtingerSobolev.dbar j (Lp.toTemperedDistributionCLM F volume 2 u))=
      Lp.toTemperedDistributionCLM F volume 2 g) :
    WirtingerSobolev.dbar j (Lp.toTemperedDistributionCLM F volume 2 (lp volume a u))=
      Lp.toTemperedDistributionCLM F volume 2 (lp volume (WirtingerEnergy.dbar j a) u+g) := by
  rw [lp_distribution,dbar_product,hg,map_add,lp_distribution]

theorem cutoff_h1 {n : ℕ} (a : 𝓢(Space n,ℂ))
    (u : Lp F 2 (volume : Measure (Space n)))
    (g : Fin n → Lp F 2 (volume : Measure (Space n)))
    (hg : ∀ j,smulLeftCLM F a (WirtingerSobolev.dbar j (Lp.toTemperedDistributionCLM F volume 2 u))=
      Lp.toTemperedDistributionCLM F volume 2 (g j)) :
    MemSobolev 1 2 (Lp.toTemperedDistributionCLM F volume 2 (lp volume a u)) := by
  have hu : MemSobolev 0 2 (Lp.toTemperedDistributionCLM F volume 2 (lp volume a u)) :=
    memSobolev_zero_iff.mpr ⟨lp volume a u,rfl⟩
  have h := WirtingerSobolev.dbar_reverse hu (fun j ↦ by
    rw [localized_dbar a u j (g j) (hg j)]
    exact memSobolev_zero_iff.mpr ⟨_,rfl⟩)
  simpa using h

theorem h1_representative_on {n : ℕ} (a : 𝓢(Space n,ℂ))
    (u : Lp F 2 (volume : Measure (Space n)))
    (g : Fin n → Lp F 2 (volume : Measure (Space n)))
    (hg : ∀ j,smulLeftCLM F a (WirtingerSobolev.dbar j (Lp.toTemperedDistributionCLM F volume 2 u))=
      Lp.toTemperedDistributionCLM F volume 2 (g j))
    {U : Set (Space n)} (hU : MeasurableSet U) (ha : ∀ x ∈ U,a x=1) :
    ∃ v : Lp F 2 (volume : Measure (Space n)),
      MemSobolev 1 2 (Lp.toTemperedDistributionCLM F volume 2 v) ∧
        (v : Space n → F)=ᵐ[volume.restrict U] (u : Space n → F) :=
  ⟨lp volume a u,cutoff_h1 a u g hg,lp_agrees_on volume a u hU ha⟩

theorem scalar_graph {n : ℕ} (a : 𝓢(Space n,ℂ))
    (u : Lp ℂ 2 (volume : Measure (Space n))) (j : Fin n)
    (g : Lp ℂ 2 (volume : Measure (Space n)))
    (hg : smulLeftCLM ℂ a (WirtingerSobolev.dbar j (Lp.toTemperedDistributionCLM ℂ volume 2 u))=
      Lp.toTemperedDistributionCLM ℂ volume 2 g) :
    (lp volume a u,lp volume (WirtingerEnergy.dbar j a) u+g) ∈ (dbar j).graph :=
  (graph_iff j _ _).mpr (localized_dbar a u j g hg)

theorem real_weak_derivative {n : ℕ} (a : 𝓢(Space n,ℂ))
    (u : Lp ℂ 2 (volume : Measure (Space n)))
    (g : Fin n → Lp ℂ 2 (volume : Measure (Space n)))
    (hg : ∀ j,smulLeftCLM ℂ a (WirtingerSobolev.dbar j (Lp.toTemperedDistributionCLM ℂ volume 2 u))=
      Lp.toTemperedDistributionCLM ℂ volume 2 (g j)) (v : Space n) :
    lp volume a u ∈ (WeakJets.weakDerivative volume [v]).domain :=
  WirtingerSobolev.weak_dbar_l2_real_derivative _ _
    (fun j ↦ scalar_graph a u j (g j) (hg j)) v

end ANNS.CutoffWirtinger
