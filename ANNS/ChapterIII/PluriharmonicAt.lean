module

public import ANNS.ChapterIII.LeviComposition
public import ANNS.ChapterIII.DdcHarmonic

/-! # ANNS III.2.75. Pluriharmonicity for complex functions, including the Hessian and ddᶜ tests. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
namespace ANNS.ChapterIII.Pluriharmonic

open Complex ComplexTangent Wirtinger Levi Filter Set Metric
open scoped Topology ContDiff ComplexConjugate Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f g : E → ℂ} {x : E} {U : Set E} {n m : ℕ}

def At (f : E → ℂ) (x : E) : Prop :=
  ContDiffAt ℝ 2 f x ∧ ∀ u v, levi f x u v = 0

def On (U : Set E) (f : E → ℂ) : Prop := ∀ x ∈ U, At f x

def AntiAt (f : E → ℂ) (x : E) : Prop := AnalyticAt ℂ (fun z ↦ conj (f z)) x

theorem At.congr (h : At f x) (e : f =ᶠ[𝓝 x] g) : At g x :=
  ⟨h.1.congr_of_eventuallyEq e.symm,fun u v ↦ (levi_congr e u v).symm.trans (h.2 u v)⟩

theorem At.conjugate (h : At f x) : At (fun z ↦ conj (f z)) x := by
  refine ⟨conjCLE.contDiff.contDiffAt.comp x h.1,fun u v ↦ ?_⟩
  rw [levi_conj h.1,h.2,map_zero]

theorem holomorphic (h : AnalyticAt ℂ f x) : At f x :=
  ⟨h.contDiffAt.restrict_scalars ℝ,fun u v ↦ levi_zero_Db
    (h.eventually_analyticAt.mono fun _ hz ↦ Db_holomorphic hz.differentiableAt v) u⟩

theorem antiholomorphic (h : AntiAt f x) : At f x := by
  simpa only [starRingEnd_self_apply] using (holomorphic h).conjugate

section Coordinates

open Matrix OneOne Cartesian Bidegree

variable {g : H m → ℂ} {F : H n → H m} {f : H n → ℂ} {x : H n}

theorem at_iff : At f x ↔ ContDiffAt ℝ 2 f x ∧ hessian f x = 0 := by
  constructor
  · rintro ⟨h,he⟩
    exact ⟨h,Matrix.ext fun i j ↦ he _ _⟩
  rintro ⟨h,he⟩
  refine ⟨h,fun u v ↦ ?_⟩
  rw [levi_matrix h,he,h_matrix,zero_mulVec,dotProduct_zero]

theorem ddc_iff : At f x ↔ ContDiffAt ℝ 2 f x ∧ ∀ u v, ddc f x u v = 0 := by
  rw [at_iff]
  exact and_congr_right fun h ↦ (ddc_vanish h).symm

theorem At.comp (hg : At g (F x)) (hF : AnalyticAt ℂ F x) : At (g ∘ F) x :=
  ⟨hg.1.comp x (hF.contDiffAt.restrict_scalars ℝ),
    fun u v ↦ (levi_comp hg.1 hF u v).trans (hg.2 _ _)⟩

theorem At.laplacian (h : At f x) : annsLaplacian f x = 0 :=
  harmonic_of_zero h.1 (at_iff.mp h).2

end Coordinates

end ANNS.ChapterIII.Pluriharmonic
