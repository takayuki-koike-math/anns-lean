module

public import ANNS.ChapterIII.DolbeaultLocalProduct

/-! # ANNS III.2.120. Representing a cutoff of the distribution by a smooth global form -/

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

variable (τ : RTest a.val.domain) (f : Data a p q) (hf : ∀ i, ContDiff ℝ ∞ (f i))

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [CompactSpace X] in
theorem coefficient_output (hy : y ∈ Domain a) (i : Rows a p q) :
    coefficient g h D a (assemble D a (output g h a τ f hf)) i y = τ y * f i y := by
  have hC : components D a (assemble D a (output g h a τ f hf)) y =
      conj (τ y) • (fun j ↦ solve g h a f j y) :=
    funext fun j ↦ detect_assemble D a _ hy j
  rw [coefficient,hC,show conj (conj (τ y) • (fun j ↦ solve g h a f j y)) =
    τ y • conj (fun j ↦ solve g h a f j y) by
      funext j
      change conj (conj (τ y) * solve g h a f j y) = τ y * conj (solve g h a f j y)
      rw [map_mul,starRingEnd_self_apply],
    Matrix.mulVec_smul,solve_eq g h a f hy]
  rfl

theorem pairing_output (u : D.Global p q) :
    pairing g h D (assemble D a (output g h a τ f hf)) u =
      ∫ y, ∑ i, f i y * input D a τ u i y := by
  refine pairing_columns g h D a _ _ (carriage_sub a τ.tsupport_subset)
    (Or.inr (assemble_support D a _ (output_support g h a τ f hf))) _ ?_ ?_
  · intro y hy
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [show input D a τ u i y = 0 from (input D a τ u i).zero_on_compl hy,mul_zero]
  · intro y hy
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coefficient_output g h D a τ f hf hy]
    change f i y * (τ y * components D a u y i) = _
    ring

theorem recover_cut {W : Set (Paired.Model a.val.dim)}
    (L : D.Global p q →L[ℂ] ℂ) (he : SmoothDensity D a L W f) (hs : tsupport τ ⊆ W) :
    ∃ w : D.Global p q, ∀ u : D.Global p q,
      L (assemble D a (input D a τ u)) = pairing g h D w u := by
  refine ⟨assemble D a (output g h a τ f he.1),fun u ↦ ?_⟩
  rw [pairing_output,assemble,map_sum,integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ ↦ he.2 i _ ((input_support D a τ u i).trans hs)
  · intro i _
    exact ((he.1 i).continuous.mul (input D a τ u i).contDiff.continuous).integrable_of_hasCompactSupport
      ((input D a τ u i).hasCompactSupport.mul_left)

end DisplayProbe.LaplaceChart

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
