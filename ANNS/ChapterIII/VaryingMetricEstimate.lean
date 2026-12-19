module

public import ANNS.ChapterIII.ProjectedDefectLimit
public import ANNS.ChapterIII.LocalizedGraphEstimate

/-! # ANNS III.2.113. A common estimate for closed data in increasing metrics -/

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

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
open L2Existence
open scoped LinearPMap

open DisplayProbe DisplayProbe.ChernPart

/-- Continuous nonnegative errors, locally uniformly bounded by a continuous
function and tending to zero almost everywhere. -/
structure VanishingErrors (w : ℕ → X → ℝ) : Prop where
  continuous : ∀ i, Continuous (w i)
  nonneg : ∀ i x,0 ≤ w i x
  bound : ∃ W : X → ℝ,Continuous W ∧ ∀ i x,w i x ≤ W x
  zero : ∀ᵐ x ∂dV g,Tendsto (fun i ↦ w i x) atTop (𝓝 0)

/-- The estimate acts on the data in a fixed metric h, and on its lifts uᵢ
in heavier metrics. There is no bound imposed on inverses of the inclusions. -/
structure CommonEstimate (u : L2Forms g h p q) (a : ℕ → P.Metric)
    (ρ m : X → ℝ) (w : ℕ → X → ℝ) where
  mono : ∀ ⦃i j : ℕ⦄,i ≤ j → Lighter (a i) (a j)
  below : ∀ i,Lighter h (a i)
  terms : ∀ i,L2Forms g (a i) p q
  lower : ∀ i,lowerL2 g (below i) p q (terms i) = u
  closed : u ∈ (dolbeault g h p q).ker
  charge : ∀ i,CostWithError g (a i) (terms i) ρ m (w i)
  errors : VanishingErrors g w

variable {g h} {u : L2Forms g h p (q+1)} {a : ℕ → P.Metric}
    {ρ m : X → ℝ} {w : ℕ → X → ℝ} (B : CommonEstimate g h u a ρ m w)
    {v : Tests P p (q+1)}

theorem dual_test_contraction {k : P.Metric} (e : Lighter h k) (t : Tests P p q) :
    ‖embed g k p q (ratioTest h k t)‖ ≤ ‖embed g h p q t‖ := by
  rw [← lowerL2_adjoint g e]
  refine ((lowerL2 g e p q).adjoint.le_opNorm _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) ((lowerL2 g e p q).opNorm_le_bound
    zero_le_one (fun y ↦ (norm_lowerL2 g e y).trans_eq (one_mul _).symm))

theorem CommonEstimate.test_bound (hg : g.Kahler) (hc : g.Complete)
    (E : Exhaustion g P) (j i : ℕ)
    {M : ℝ} (hw : WindowBound (localized (E.terms j) (w i)) M)
    {z : L2Forms g (a i) p (q+1)} (hz : Projects g (B.below i) v z) :
    ‖⟪embed g h p (q+1) v,u⟫_ℂ‖ ≤ allowance (∫ x,ρ x ∂dV g) (tailMass g E m j)
      (radius j) ‖embed g h p (q+1) v‖ 0 ‖embed g h p q (testB g h p q v)‖
      (2 * defect g (a i) (localized (E.terms j) (w i)) z) := by
  have ht : B.terms i ∈ (dolbeault g (a i) p (q+1)).ker :=
    (lowerL2_closed g (B.below i) _).mp (by rw [B.lower];exact B.closed)
  have he := hz.pair _ ht
  rw [B.lower] at he
  rw [← he,norm_inner_symm]
  refine (localized_graph_bound g (a i) E j hg hc (B.charge i) hw hz.closed
    (hz.adjoint g)).trans ?_
  exact allowance_mono (integral_nonneg (B.charge i).nonneg)
    (tail_nonnegative g E j (B.charge i).positive) (radius_pos j).le
    (norm_nonneg _) le_rfl (norm_nonneg _) (hz.norm g) le_rfl
    (dual_test_contraction (g := g) (B.below i) _) le_rfl

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
