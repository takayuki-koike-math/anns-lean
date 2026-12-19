module

public import ANNS.ChapterIII.DolbeaultCutAction

/-! # ANNS III.2.120. Adding the localized inputs over a smooth partition of unity -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


set_option backward.defeqAttrib.useBackward true
open GraphCore L2Existence
open scoped LinearPMap

open DisplayProbe
set_option maxRecDepth 4096

open scoped ENNReal
set_option maxHeartbeats 2100000

open FormTopology Dolbeault
variable [CompactSpace X] (D : Cover P) (p q : ℕ)

namespace DisplayProbe.LaplaceChart
open LocalDolbeault TensorProduct ANNS.EllipticLocal
variable {p q} (a : P.Inside ⊤) (l : Slot a.val.dim r p q) (φ : Bidegree.Test a.val.domain)
omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

omit [CompactSpace X]
open AnalyticGeometry.Integration.Restriction
open scoped ComplexConjugate
variable {y : Paired.Model a.val.dim}

theorem cut_sum {ι : Type} [Fintype ι] (d : ι → P.Inside ⊤) (c : ∀ i, Cut (d i))
    (he : ∀ x, ∑ i, (c i).val x = 1) (u : D.Global p q) :
    ∑ i, cutAction D (d i) (c i) u = u := by
  apply (D.readForm p q).injective
  apply Form.point_ext
  intro a x hx _ j
  let e : P.Form ⊤ p q →ₗ[ℂ] Bidegree.Alg a.dim := {
    toFun v := Form.point v a x j
    map_add' v w := Form.point_add v w a x j
    map_smul' t v := Form.point_smul v a x j t }
  change e _ = e _
  rw [map_sum,map_sum]
  change (∑ i, Form.point (D.readForm p q (cutAction D (d i) (c i) u)) a x j) =
    Form.point (D.readForm p q u) a x j
  simp only [cut_everywhere D _ _ _ _ hx,← Finset.sum_smul,← Complex.ofReal_sum,he,
    Complex.ofReal_one,one_smul]

theorem cut_partition [CompactSpace X] (b : A.Pure n) (d : X → P.Inside ⊤)
    (W : ∀ x, Set (Paired.Model (d x).val.dim)) (ho : ∀ x, IsOpen (W x))
    (hp : ∀ x, x ∈ patch (d x) (W x)) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → X) (c : ∀ i, Cut (d (w i))),
      (∀ i, tsupport (cutTest (d (w i)) (c i)) ⊆ W (w i)) ∧
      ∀ x, ∑ i, (c i).val x = 1 := by
  let := b.charted
  let := b.real ∞
  obtain ⟨Q⟩ := CompactSmoothPartition.exists_of_isCompact (E := H n) isCompact_univ
    (U := fun x ↦ patch (d x) (W x)) (fun x ↦ patch_open _ (ho x))
    (fun y _ ↦ mem_iUnion.mpr ⟨y,hp y⟩)
  let c : ∀ i : Q.Index, Cut (d (Q.chart i)) := fun i ↦
    ⟨Q.weight i,smooth_weight P b (Q.weight i).contMDiff,Q.compact i,
      (Q.subordinate i).trans inter_subset_left⟩
  refine ⟨Q.Index,inferInstance,Q.chart,c,fun i ↦ ?_,fun x ↦ Q.sum_eq_one x (mem_univ _)⟩
  exact (cutTest_support _ _).trans (image_subset_iff.mpr
    ((Q.subordinate i).trans inter_subset_right))

end DisplayProbe.LaplaceChart

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
