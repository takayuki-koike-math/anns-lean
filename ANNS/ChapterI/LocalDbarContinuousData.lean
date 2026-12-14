module

public import ANNS.ChapterI.LocalWeakDerivatives
public import ANNS.ChapterI.ContinuousLocalLp

/-! # ANNS I.8.39 from local weak data

Continuous (hence smooth) d-bar data imply L2 holomorphic derivatives on
relatively compact subdomains. A bounded-neighborhood version records the
closure containment in the ANNS statement (v1.2, printed p.155).
The proof constructs all cutoffs and proves every localization equation.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory
open scoped ContDiff

namespace ANNS.LocalWeakWirtinger
open WeakWirtinger

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem local_del_l2_of_continuous {n : ℕ} {Ω U : Set (Space n)}
    (hΩ : IsOpen Ω) (hU : MeasurableSet U) (hK : IsCompact (closure U))
    (hUΩ : closure U ⊆ Ω) {f : Space n → F}
    (hf : LocalLp.On f 2 volume Ω) (g : Fin n → Space n → F)
    (hg : ∀ j,ContinuousOn (g j) Ω) (hw : ∀ j,HasDbarOn Ω f (g j) j)
    (j : Fin n) :
    ∃ v : Space n → F,MemLp v 2 (volume.restrict U) ∧ HasDelOn U f v j :=
  local_del_l2 hΩ hU hK hUΩ hf g (fun j ↦ LocalLp.continuousOn volume 2 hΩ (hg j)) hw j

theorem lemma_I_8_39 {n : ℕ} {U V : Set (Space n)}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : closure U ⊆ V)
    (hVb : Bornology.IsBounded V) {f : Space n → F}
    (hf : LocalLp.On f 2 volume V) (g : Fin n → Space n → F)
    (hg : ∀ j,ContDiffOn ℝ ∞ (g j) V) (hw : ∀ j,HasDbarOn V f (g j) j)
    (j : Fin n) :
    ∃ v : Space n → F,MemLp v 2 (volume.restrict U) ∧ HasDelOn U f v j := by
  have hK : IsCompact (closure U) := Metric.isCompact_of_isClosed_isBounded
    isClosed_closure (hVb.subset hUV)
  exact local_del_l2_of_continuous hV hU.measurableSet hK hUV hf g
    (fun j ↦ (hg j).continuousOn) hw j

end ANNS.LocalWeakWirtinger
