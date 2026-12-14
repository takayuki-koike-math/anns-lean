module

public import ANNS.ChapterI.ManifoldTestExterior

/-! # Exterior differentiation is independent of the chosen form cover

The compact-current operator uses the strong dual of all smooth forms. The
cover comparison follows from the actual derivative overlap identity, not
from an assumed naturality of the constructed operator.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Bundle
open scoped Manifold ContDiff

namespace ANNS.ManifoldExteriorDerivative

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {p : ℕ}
    (A D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance instManifoldExteriorCoverChangesModelGroup :
    NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldExteriorCoverChangesModelComplex :
    NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldExteriorCoverChangesModelReal :
    NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldExteriorCoverChangesFiberGroup :
    ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance

theorem scalarForm_changeCover (f : ManifoldSimplexCurrents.SmoothForms (m := p) A) :
    ManifoldSimplexCurrents.scalarForm D
      ((A.formCover (Fin p)).changeCover (D.formCover (Fin p)) f)=
        ManifoldSimplexCurrents.scalarForm A f := by
  funext x
  unfold ManifoldSimplexCurrents.scalarForm
  rw [(A.formCover (Fin p)).changeCover_preserves_section (D.formCover (Fin p)) f]

theorem smoothD_changeCover (f : ManifoldSimplexCurrents.SmoothForms (m := p) A) :
    (A.formCover (Fin (p+1))).changeCover (D.formCover (Fin (p+1))) (smoothDCLM A f)=
      smoothDCLM D ((A.formCover (Fin p)).changeCover (D.formCover (Fin p)) f) := by
  apply scalarForm_injective D
  rw [scalarForm_changeCover]
  change ManifoldSimplexCurrents.scalarForm A (smoothD A f)=
    ManifoldSimplexCurrents.scalarForm D (smoothD D _)
  rw [smoothD_scalarForm,smoothD_scalarForm,scalarForm_changeCover]
  funext x
  let j := (A.modelCover.covers x).choose
  let k := (D.modelCover.covers x).choose
  have hη := coordinate_smooth D ((A.formCover (Fin p)).changeCover (D.formCover (Fin p)) f) k
  rw [scalarForm_changeCover] at hη
  exact inChart_eq _ _ (A.modelCover.chart_smooth j) (D.modelCover.chart_smooth k) _
    (A.modelCover.covers x).choose_spec (D.modelCover.covers x).choose_spec
    ((hη.differentiableOn (by simp)).differentiableAt
      ((D.chart k).open_target.mem_nhds ((D.chart k).map_source (D.modelCover.covers x).choose_spec)))

def compactCurrentD (q : ℕ) :
    StrongDual ℂ (ManifoldSimplexCurrents.SmoothForms (m := p+1) A) →L[ℂ]
      StrongDual ℂ (ManifoldSimplexCurrents.SmoothForms (m := p) A) :=
  ((-1 : ℂ)^(q+1)) • Distribution.extend (smoothDCLM A)

theorem compactCurrentD_apply (q : ℕ)
    (T : StrongDual ℂ (ManifoldSimplexCurrents.SmoothForms (m := p+1) A))
    (f : ManifoldSimplexCurrents.SmoothForms (m := p) A) :
    compactCurrentD A q T f=(-1 : ℂ)^(q+1)*T (smoothDCLM A f) := rfl

theorem compactCurrentD_square (q : ℕ)
    (T : StrongDual ℂ (ManifoldSimplexCurrents.SmoothForms (m := p+2) A)) :
    compactCurrentD A (q+1) (compactCurrentD A q T)=0 := by
  apply ContinuousLinearMap.ext
  intro f
  rw [compactCurrentD_apply,compactCurrentD_apply]
  change (-1 : ℂ)^(q+2)*((-1 : ℂ)^(q+1)*T (smoothD A (smoothD A f)))=0
  rw [smoothD_square,map_zero,mul_zero,mul_zero]

end ANNS.ManifoldExteriorDerivative
