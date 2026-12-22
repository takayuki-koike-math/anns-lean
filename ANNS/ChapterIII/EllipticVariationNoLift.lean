module

public import ANNS.ChapterIII.EllipticVariationVertical

/-! # ANNS Exercise III.1. There is no holomorphic lift even near the central fiber -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function Metric TopologicalSpace
open scoped Classical Topology ContDiff
namespace ANNS.ChapterIII.EllipticVariation

open ComplexGeometry ComplexTangent ANNS
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600

local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

variable {u v : Pair} {t z : ℂ}

variable {x y w : Total} {p q : Torus} {a : H 2}

open AnalyticGeometry.Adjunction HolBundle HolBundle.Presentation
open scoped Manifold

variable {c : ℂ} {U : Opens Total}

theorem speed_zero (s : ∀ x, TX.V x)
    (d : ∀ z,TX.data.Good s (fiber z))
    (l : ∀ z,push (fiber z) (s (fiber z)) = direction c center) :
    c = 0 :=
  (vertical_period s c).zero fun z => (vertical_analytic s c d l z).differentiableAt

theorem no_lift (hU : project ⁻¹' {center} ⊆ (U : Set Total)) (hc : c ≠ 0) :
    ¬ ∃ s : ∀ x : U,TX.V x.val,TX.data.IsSection U s ∧
      ∀ x : U,push x.val (s x) = direction c (project x.val) := by
  rintro ⟨s,d,l⟩
  have h (z : ℂ) : fiber z ∈ U := hU (show project (fiber z) = center from rfl)
  apply hc
  refine speed_zero (Presentation.extend s) (fun z => (TX.data.section_iff s).mp d _ (h z)) ?_
  intro z
  exact (congrArg (push (fiber z)) (Presentation.extend_eq s ⟨fiber z,h z⟩)).trans (l ⟨fiber z,h z⟩)

theorem no_full_preimage (W : Opens base) (h : center ∈ W) :
    let U := (Opens.comap (⟨project,continuous_fst⟩ : C(Total,↥base))) W
    ¬ ∃ s : ∀ x : U,TX.V x.val,TX.data.IsSection U s ∧
      ∀ x : U,push x.val (s x) = direction 1 (project x.val) := by
  dsimp only
  apply no_lift _ one_ne_zero
  intro x hx
  change project x = center at hx
  change project x ∈ W
  rwa [hx]

end ANNS.ChapterIII.EllipticVariation
