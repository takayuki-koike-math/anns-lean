module

public import ANNS.ChapterIII.FastL2Approximation

/-! # ANNS III.2.107–108. Almost everywhere representatives obtained by absolutely convergent increments -/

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


open Finset
variable {u v : L2Forms g h p q} {f w : (x : X) → Fibre g h p q x}

/-- A section is a representative if dominated approximants converge both in the
completion and almost everywhere in the actual pointwise seminorm. -/
def Represents (u : L2Forms g h p q) (f : (x : X) → Fibre g h p q x) : Prop :=
  ∃ (a : ℕ → Tests P p q) (B : X → ℝ), MemLp B 2 (dV g) ∧
    Tendsto (fun i ↦ embed g h p q (a i)) atTop (𝓝 u) ∧
    ∀ᵐ x ∂dV g, Tendsto (fun i ↦ atFibre g h p q x (a i)) atTop (𝓝 (f x)) ∧
      ∀ i, ‖atFibre g h p q x (a i)‖ ≤ B x

theorem represents_test (a : Tests P p q) :
    Represents g h (embed g h p q a) (fun x ↦ atFibre g h p q x a) :=
  ⟨fun _ ↦ a,_,atFibre_mem g h a,tendsto_const_nhds,
    ae_of_all _ (fun _ ↦ ⟨tendsto_const_nhds,fun _ ↦ le_rfl⟩)⟩

theorem exists_rep (u : L2Forms g h p q) : ∃ f, Represents g h u f := by
  obtain ⟨a,ha,hs⟩ := fast_sequence g h u
  obtain ⟨B,hB⟩ := sum_norm_majorant g h hs
  let t (x : X) (i : ℕ) := atFibre g h p q x (a i)
  refine ⟨fun x ↦ limUnder atTop (t x),a,_,(atFibre_mem g h (a 0)).add (Lp.memLp B),ha,?_⟩
  filter_upwards [hB] with x hx
  have hd : HasSum (fun i ↦ dist (t x i) (t x (i+1))) (B x) := by
    convert hx using 1
    ext i
    rw [dist_comm,dist_eq_norm,_root_.map_sub (atFibre g h p q x)]
  obtain ⟨_,hconv⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hd.summable)
  rw [hconv.limUnder_eq]
  refine ⟨hconv,
    fun i ↦ ?_⟩
  have hlim := hd.summable.sum_le_tsum (Finset.range i) (fun _ _ ↦ dist_nonneg)
  rw [hd.tsum_eq] at hlim
  have hlt := (dist_le_range_sum_dist (t x) i).trans hlim
  change ‖t x i‖ ≤ ‖t x 0‖ + B x
  rw [dist_eq_norm, norm_sub_rev] at hlt
  have ht := norm_add_le (t x 0) (t x i - t x 0)
  rw [add_sub_cancel] at ht
  exact ht.trans (by gcongr)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
