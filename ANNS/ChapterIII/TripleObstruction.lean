module

public import ANNS.ChapterIII.TripleExtensions

/-! # ANNS III.2.92. The three directional derivatives cannot be restrictions of a single real derivative. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.TriplePoint

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical


open OneOne Hypersurface Levi Jet ComplexTangent Wirtinger Pluriharmonic Strict

variable {z x y v : H 2} {t r δ : ℝ}

theorem no_derivative {f : H 2 → ℝ} (hd : DifferentiableAt ℝ f 0)
    (he : ∀ᶠ z in 𝓝 (0 : H 2), poly z = 0 → traceFn z = f z) : False := by
  let v : H 2 := ![1,0]
  let w : H 2 := ![0,1]
  have hv := slope hd he (v := v) (zero_iff.mpr (Or.inr (Or.inl rfl)))
  have hw := slope hd he (v := w) (zero_iff.mpr (Or.inl rfl))
  have hg : (v+w) 0 = (v+w) 1 := by simp [v,w]
  have h := slope hd he (v := v+w) (zero_iff.mpr (Or.inr (Or.inr hg)))
  rw [map_add,hv,hw,axis (x := v) (Or.inr rfl),axis (x := w) (Or.inl rfl),diag hg] at h
  simp [v,w] at h

theorem no_germ :
    ¬ ∃ f : H 2 → ℝ,DifferentiableAt ℝ f 0 ∧
      ∀ᶠ z in 𝓝 (0 : H 2), poly z = 0 → traceFn z = f z :=
  fun ⟨_,hd,he⟩ ↦ no_derivative hd he

end ANNS.ChapterIII.Plurisubharmonic.TriplePoint
