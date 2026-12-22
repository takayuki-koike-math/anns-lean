module

public import ANNS.ChapterIII.KodairaRootWeights

/-! # ANNS v1.2 pp.483–484. Chern form of the m-th root, without a pure dimension hypothesis -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms

open ComplexTangent Atlas HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open Plurisubharmonic Plurisubharmonic.Strict
open scoped ContDiff

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    (K L : HolBundle.Object A 1) {x : X} {m n : ℕ}


theorem chern_at (h : L.data.Metric) (a : L.data.Display) (ha : x ∈ a.base) :
    realAt (h.chernReal ⊤) a x = (2 * Real.pi)⁻¹ • h.iCurvature a x := by
  have ht : 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [h.iCurvature_eq a ha,ht,Complex.coe_smul,inv_smul_smul₀ (by positivity)]

variable [T2Space X] [ParacompactSpace X]

/-- Equality in the space of global real two-forms with displays indexed by L. -/
theorem root_chern (h : L.data.Metric) (k : (Line.power L m).data.Metric) (hm : 0 < m) :
    (rootMetric L h k).chernReal ⊤ =
      (m:ℝ)⁻¹ • reframe (Line.power L m) L (k.chernReal ⊤) := by
  apply real_ext
  intro a y ha _
  obtain ⟨b,hb,he⟩ := root_curvature L h k hm a ha
  rw [at_smul (X:=TopCat.of X),reframe_at _ a b ha hb,
    chern_at L _ a ha,chern_at (Line.power L m) k _ (aligned_mem a b ha hb),he,smul_comm]

end ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms
