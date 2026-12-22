module

public import ANNS.ChapterIII.WeightedBidegree
public import ANNS.ChapterIII.TensorComplexHessian

/-! # ANNS III.2.100. Unweighted and weighted currents associated to a finite family of compact pieces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1670000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open scoped BoundedContinuousFunction

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {g r : H n → ℝ}

structure Family (p n : ℕ) where
  ι : Type
  fintype : Fintype ι
  sheet : ι → Piece p n

attribute [instance] Family.fintype

namespace Family

variable (P : Family p n)

def Inside (U : Opens (H n)) : Prop :=
  ∀ i, MapsTo (P.sheet i).F (P.sheet i).box U

def Admissible (u : H n → WithBot ℝ) : Prop :=
  ∀ i, (P.sheet i).Admissible u

def L1 (g : H n → ℝ) : Prop := ∀ i,(P.sheet i).L1 g

theorem one : P.L1 (fun _ ↦ 1) := fun i ↦ (P.sheet i).one

theorem mass (ha : P.Admissible u) : P.L1 (realValue u) := fun i ↦ (ha i).integrable

theorem smooth_mass (hf : P.Inside U) (hg : ContinuousOn g U) : P.L1 g :=
  fun i ↦ (P.sheet i).of_continuous hg (hf i)

def functional (Ω : Opens (H n)) (hg : P.L1 g) : Field (Test Ω) n →ₗ[ℂ] ℂ :=
  ∑ i,(P.sheet i).integral (hg i)

theorem functional_apply (hg : P.L1 g) (η : Field (Test Ω) n) :
    P.functional Ω hg η = ∑ i,(P.sheet i).integral (hg i) η := by
  rw [functional,LinearMap.sum_apply]

theorem isCurrent (Ω : Opens (H n)) (hg : P.L1 g) : IsCurrent (P.functional Ω hg) := by
  intro w
  simp_rw [functional_apply]
  exact continuous_finsetSum _ (fun i _ ↦ (P.sheet i).continuous (hg i) w)

theorem bidim (Ω : Opens (H n)) (hg : P.L1 g) : Bidimension p p (P.functional Ω hg) := by
  intro r s hn η hη
  rw [functional_apply]
  exact Finset.sum_eq_zero (fun i _ ↦ (P.sheet i).pure (hg i) hn η hη)

def weighted (Ω : Opens (H n)) (hg : P.L1 g) : Field (Current Ω) n :=
  reconstruct (P.isCurrent Ω hg)

theorem weighted_action (Ω : Opens (H n)) (hg : P.L1 g) :
    action Ω (P.weighted Ω hg) = P.functional Ω hg :=
  action_reconstruct _

theorem weighted_type (Ω : Opens (H n)) (hg : P.L1 g) :
    P.weighted Ω hg ∈ forms (Current Ω) n (n-p) (n-p) :=
  reconstruct_type _ (P.bidim Ω hg)

theorem weighted_real (Ω : Opens (H n)) (hg : P.L1 g) :
    barField (barCurrent Ω) (P.weighted Ω hg) = P.weighted Ω hg := by
  apply action_ext
  intro φ v
  rw [action_bar,weighted_action,functional_apply,functional_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [(P.sheet i).real,starRingEnd_self_apply]

end Family

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
