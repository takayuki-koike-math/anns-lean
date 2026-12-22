module

public import ANNS.ChapterIII.NadelTestInner

/-! # ANNS III.2.135. From current equations back to maximal Hilbert graphs -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

namespace Nadel

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096


open Multiplier.Growth Plurisubharmonic Plurisubharmonic.Representation
variable {s : P.SingularMetric} {φ ε : X → ℝ} {χ : ℝ → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
    {v : X → ℝ} {w : ∀ x,Fibre g h n (q+1) x}
open L2Existence
open scoped LinearPMap

open DisplayProbe
open LocalDolbeault Positivity TensorProduct
variable {S : Set X} {a : ℕ → P.Metric} {f : ∀ x,Fibre g h p q x}


variable {d : P.Inside ⊤} (hc : IsCompact S) (hd : S ⊆ d.val.base)
    (c : Cut d) (he : ∀ y ∈ S,c.val y = 1) {v : Tests P p q} (hv : Supported v.val S)


include hc hd he in
theorem local_dual (u : L2Forms g h p q) {t : Tests P p (q+1)} (ht : Supported t.val S) :
    ⟪embed g h p q (testB g h p q t),u⟫_ℂ =
      dualEvaluation g h hc hd c t ht (P.currentDbar ⊤ p q (asDistribution g h p q u)) := by
  have heq : Continuous fun u => dualEvaluation g h hc hd c t ht
      (P.currentDbar ⊤ p q (asDistribution g h p q u)) :=
    continuous_finsetSum _ fun i _ => distribution_d_continuous g h d p q i.1 _
  refine (embed_dense g h p q).induction_on u
    (isClosed_eq (continuous_const.inner continuous_id) heq) (fun z => ?_)
  have h₁ := (weak_iff g h _ _).mp (smooth_in_domain g h z) t
  change ⟪embed g h p q (testB g h p q t),embed g h p q z⟫_ℂ = _
  rw [← h₁,pairing g h hc hd c he ht,asDistribution_test,asDistribution_test,
    embedForm_dbar,testAsForm_d]

open DisplayProbe.ChernPart

theorem current_graph {u : L2Forms g h p q} {y : L2Forms g h p (q+1)}
    (hdiff : P.currentDbar ⊤ p q (asDistribution g h p q u) = asDistribution g h p (q+1) y) :
    (u,y) ∈ (dolbeault g h p q).graph := by
  apply (weak_iff g h u y).mpr
  intro t
  obtain ⟨K,hK,ht⟩ := test_compact t
  obtain ⟨a,ha⟩ := cutoff_on P b hK
  obtain ⟨ι,hi,d,W,hs⟩ := a.split b
  let χ := fun i => (W i).small.toMultiplier
  let w := fun i => scalarTest (χ i).smooth p (q+1) t
  have hsum : t = ∑ i,w i := by
    apply tests_ext g h
    intro z
    simp only [w,map_sum,scalarTest_point,← Finset.sum_smul,χ,← hs]
    by_cases hz : z ∈ K
    · rw [ha z hz,one_smul]
    rw [atFibre_off g h ht hz,smul_zero]
  rw [hsum,map_sum,map_sum,map_sum,sum_inner,sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht' : Supported (w i).val (tsupport (W i).small.val) := by
    intro a z hn
    rw [show (w i).val = _ from scalarTest_val (χ i).smooth t,multiple_values]
    simp only [χ,Cut.toMultiplier,image_eq_zero_of_notMem_tsupport hn,Complex.ofReal_zero,zero_smul]
  have hc := (W i).small.compact
  have hd := (W i).small.within_base
  obtain ⟨c,hc'⟩ := unit_cut b (d := d i) hc hd
  rw [pairing g h hc hd c hc' ht',local_dual g h hc hd c hc' u ht',hdiff]

theorem graph_iff {u : L2Forms g h p q} {y : L2Forms g h p (q+1)} :
    (u,y) ∈ (dolbeault g h p q).graph ↔
      P.currentDbar ⊤ p q (asDistribution g h p q u) = asDistribution g h p (q+1) y :=
  ⟨graph_current g h,current_graph g h⟩


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
