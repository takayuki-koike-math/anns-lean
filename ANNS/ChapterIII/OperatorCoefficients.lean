module

public import ANNS.ChapterIII.AtlasLinearMaps

/-! # ANNS III.2.11. Operator coefficients in complex coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

variable {E D K : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup K] [NormedSpace ℂ K]

theorem good_const (v : E) : A.Good (fun _ ↦ v) x := analyticAt_const

theorem good_components {ι : Type} [Fintype ι] {u : X → ι → E} :
    A.Good u x ↔ ∀ i, A.Good (fun z ↦ u z i) x :=
  analyticAt_pi_iff (f := fun i z ↦ u ((A.chart x).e.symm z) i)

theorem good_columns [CompleteSpace E] {L : X → H n →L[ℂ] E} :
    A.Good L x ↔ ∀ j : Fin n, A.Good (fun z ↦ L z (Pi.single j 1)) x := by
  refine ⟨fun h j ↦ h.clm_apply (good_const _),fun h ↦ ?_⟩
  let e : (H n →L[ℂ] E) ≃L[ℂ] Fin n → E := ContinuousLinearEquiv.piRing (Fin n)
  have hu : A.Good (e ∘ L) x := good_components.mpr h
  apply (hu.postcomp (e.symm.analyticAt _)).congr
  exact Eventually.of_forall fun y ↦ e.symm_apply_apply (L y)

theorem Good.clm_comp [CompleteSpace E] [CompleteSpace D] [CompleteSpace K]
    {L : X → D →L[ℂ] K} {R : X → E →L[ℂ] D} (hl : A.Good L x) (hr : A.Good R x) :
    A.Good (fun z ↦ (L z).comp (R z)) x := by
  let e := (A.chart x).e
  have h₁ : ContDiffAt ℂ ω (L ∘ e.symm) (e x) := AnalyticAt.contDiffAt hl
  have h₂ : ContDiffAt ℂ ω (R ∘ e.symm) (e x) := AnalyticAt.contDiffAt hr
  exact (h₁.clm_comp h₂).analyticAt

theorem action_iff {L : X → H n →L[ℂ] H m} :
    (∀ v, (A.prod (plain n)).RegularAt (A.prod (plain m))
      (fun z ↦ (z.1,L z.1 z.2)) (x,v)) ↔ A.Good L x := by
  refine ⟨fun h ↦ good_columns.mpr fun i ↦ ?_,fun h v ↦ product_action h v⟩
  let v : H n := Pi.single i 1
  have hc : A.RegularAt (plain n) (fun _ ↦ v) x := regular_plain.mpr (good_const _)
  have hp := (identity A x).pair hc
  have hz := regular_plain.mp (prod_iff.mp (h v)).2
  exact hz.comp (F := fun y ↦ (y,v)) hp

end Atlas

end ANNS.ChapterIII.ComplexGeometry
