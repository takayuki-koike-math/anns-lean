module

public import ANNS.ChapterIII.DolbeaultCutSum

/-! # ANNS III.2.120. Distributional regularity on a compact complex manifold by I.8.31 -/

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

theorem global_regular (L : D.Global p q →L[ℂ] ℂ) (v : D.Global p q)
    (he : ∀ u, L (onGlobal g h D p q u) = pairing g h D v u) :
    ∃ w : D.Global p q, ∀ u, L u = pairing g h D w u := by
  choose d hd using fun x ↦ inside P (U := ⊤) (show x ∈ (⊤ : Opens X) from trivial)
  choose W ho hw _ f hf using fun x ↦ local_regular g h D (d x) L v he (of_base _ (hd x))
  obtain ⟨ι,_,w,c,hs,hc⟩ := cut_partition b d W ho (fun x ↦ ⟨hd x,hw x⟩)
  choose z hz using fun i ↦ recover_cut g h D (d (w i)) (cutTest _ (c i))
    (f (w i)) L (hf (w i)) (hs i)
  refine ⟨∑ i, z i,fun u ↦ ?_⟩
  conv_lhs => rw [← cut_sum D (fun i ↦ d (w i)) c hc u,map_sum]
  rw [pairing,map_sum,sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ hz i u

theorem box_regular (p : ℕ) : FrechetHodge.Regular (dolComplex g h D p) := by
  intro q L f he
  refine global_regular g h D L f (fun u ↦ ?_)
  have hbox : onGlobal g h D p q u = FrechetHodge.box (dolComplex g h D p) q u := by
    apply (D.readForm p q).injective
    rw [box_dol]
    exact LinearEquiv.apply_symm_apply _ _
  rw [hbox]
  exact he u

end DisplayProbe.LaplaceChart

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
