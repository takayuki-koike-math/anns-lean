module

public import ANNS.ChapterIII.DolbeaultGramRead
public import ANNS.ChapterIII.DolbeaultGramSolve
public import ANNS.ChapterIII.ProbeIntegral

/-! # ANNS III.2.120. Pairing with a supported form, with no change of Lebesgue normalization -/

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
open LocalDolbeault ANNS.EllipticLocal AnalyticGeometry.Integration.Restriction
open scoped ComplexConjugate
variable {p q} (a : P.Inside ⊤) {y : Paired.Model a.val.dim}

def pairing (v u : D.Global p q) := ⟪inclusionL g h D p q v,inclusionL g h D p q u⟫_ℂ

theorem pairing_columns (v u : D.Global p q) (hk : K ⊆ a.val.base)
    (hs : Supported (mixed D p q u) K ∨ Supported (mixed D p q v) K)
    (F : Paired.Model a.val.dim → ℂ) (ho : ∀ y ∉ Domain a, F y = 0)
    (he : ∀ y ∈ Domain a, F y = ∑ i, coefficient g h D a v i y * components D a u y i) :
    pairing g h D v u = ∫ y, F y := by
  rw [pairing,inclusionL_apply,inclusionL_apply,embed_inner]
  change l2 g h (mixed D p q u) (mixed D p q v) = _
  let f := point g h (mixed D p q u) (mixed D p q v)
  let G := clip a (fun z ↦ (factor g a.val.e z : ℂ) * f (a.val.e.symm z))
  have hx : ∀ x ∉ a.val.base, f x = 0 := fun _ hn ↦
    point_off g h hs (fun h' ↦ hn (hk h'))
  rw [l2]
  change (∫ x, f x ∂dV g) = _
  rw [exchange g a f (point_continuous _ _ _ _) hx G (ae_eq_refl G),
    ← (paired_lebesgue a.val.dim).integral_comp
      (Paired.join a.val.dim).toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ Domain a
  · rw [he y hy,integrated_columns g h D a u v hy]
    exact clip_in _ (show Paired.join _ y ∈ a.val.domain from hy)
  · rw [ho y hy]
    exact clip_out _ (show Paired.join _ y ∉ a.val.domain from hy)

end DisplayProbe.LaplaceChart

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
