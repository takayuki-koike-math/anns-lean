module

public import ANNS.ChapterIII.OhsawaPositiveMetric
public import ANNS.ChapterIII.GlobalLeviMatrix

/-! # ANNS III.2.196. From the centered Hessian to plurisubharmonicity. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2310000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
open KodairaEmbedding Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ} {K : Set X} {W U : Opens X}
variable (L : HolBundle.Object A 1) (h : L.data.Metric) (g : Fundamental.Metric b)
open ComplexGeometry.AnalyticGeometry.Exhaustion
open Plurisubharmonic.PotentialCurrent
variable (F : L.data.Frame U) {a : ℝ} {s : X → ℝ}
open Atlas Atlas.Pure OneOne
open ANNS.ChapterIII.Ohsawa.Hartogs (inside inside_smooth levi_inside)
open Fundamental.Metric (PshExhaustion)
local notation "𝒪ₚ" b:arg U:arg => Atlas.open_pure b U

theorem psh_of_nonnegative (d : A.RealCOn ∞ ψ univ)
    (ps : ∀ x, (levi b ψ x).PosSemidef) : A.PshOn (Plane.ofReal ψ) univ := by
  intro x _
  let a := b.coord x
  have ha := b.admitted x
  have hx := b.mem x
  apply (Atlas.psh_iff ha hx).mpr
  let S := Atlas.coordsOn (⟨n,a⟩ : Chart X) univ
  have o : IsOpen S := Atlas.open_coords _ isOpen_univ
  refine ⟨S,o,Atlas.mem_coords hx (mem_univ x),?_⟩
  apply (proposition_2_81 o ((d.chart ha).of_le (by simp))).mpr
  intro z hz
  change (matrix (ψ ∘ a.symm) z).PosSemidef
  rw [← Fundamental.Metric.globalLevi_chart (h := b) d ha hz.1]
  exact (Sylvester.posSemidef_pull _ (b.toPoint_ne ha hz.1)).mpr (ps _)

theorem strict_of_positive (d : A.RealCOn ∞ ψ univ)
    (ps : (levi b ψ x).PosDef) : A.StrictPshAt (Plane.ofReal ψ) x := by
  refine (Atlas.strict_hessian_at (b.admitted x) (b.mem x) ?_).mpr ps
  exact (Atlas.realC_iff (b.admitted x) (b.mem x)).mpr
    (((Atlas.realC_iff (b.admitted x) (b.mem x)).mp (d x trivial)).of_le (by simp))

end ANNS.ChapterIII.Ohsawa

