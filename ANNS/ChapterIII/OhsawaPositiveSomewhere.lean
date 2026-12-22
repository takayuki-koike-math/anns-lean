module

public import ANNS.ChapterIII.OhsawaDampSmooth

/-! # ANNS III.2.196. Curvature sums for a line metric positive at a single point. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2580000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.ClosedRange

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
variable {Ω : Opens (H n)}
open LocalDolbeault
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (Bundle.TotalSpace (H 1) V)]
variable {P : Presentation A V 1}
open ANNS.NonnegativeCohomology Dolbeault
variable {b : A.Pure n}
variable (g : Fundamental.Metric b) (h : P.Metric)
variable {φ : X → ℝ}
open Nadel
open Fundamental.Metric (PshExhaustion)
open Plurisubharmonic Plurisubharmonic.Strict
open scoped Matrix
open Atlas Atlas.Pure

theorem eigen_nonnegative {G R : OneOne.Mat n} (hg : G.PosDef) (hr : R.PosSemidef)
    (i : Fin n) : 0 ≤ eigen hg hr.isHermitian i := by
  let c := increasingFrame hg hr.isHermitian
  have he := OneOne.h_semidef hr (c.B *ᵥ OneOne.e i)
  rw [c.entry i] at he
  rw [← increasing_values]
  exact (Complex.nonneg_iff.mp he).1

theorem sum_nonnegative (e : q ≤ n)
    (d : (centralCurvature h b x).PosSemidef) : 0 ≤ gammaSum g h e x := by
  rw [gammaSum,firstSum]
  apply Finset.sum_nonneg
  intro i _
  change 0 ≤ eigenvalue g h x (i.castLE e)
  rw [eigenvalue_center]
  exact eigen_nonnegative _ d _

theorem sum_positive (e : q ≤ n) (k : 0 < q)
    (d : (centralCurvature h b x).PosDef) : 0 < gammaSum g h e x := by
  apply firstSum_pos e k
  intro i
  rw [eigenvalue_center]
  exact eigen_positive _ d _

structure PositiveSomewhere (b : A.Pure n) (h : P.Metric) : Prop where
  nonneg : ∀ x, (centralCurvature h b x).PosSemidef
  positive : ∃ x, (centralCurvature h b x).PosDef

theorem PositiveSomewhere.damped (s : PositiveSomewhere b h) (d : Damping A φ) :
    PositiveSomewhere b (dampMetric h d) := by
  obtain ⟨x,a⟩ := s.positive
  refine ⟨fun y => ?_,x,?_⟩
  · rw [centralCurvature,damp_matrix]
    exact (s.nonneg y).add (added_positive d _ _)
  · rw [centralCurvature,damp_matrix]
    exact a.add_posSemidef (added_positive d _ _)

theorem PositiveSomewhere.open_set (s : PositiveSomewhere b h) (e : q+1 ≤ n) :
    ∃ U : Opens X, (U : Set X).Nonempty ∧ ∀ x ∈ U, 0 < gammaSum g h e x := by
  obtain ⟨x,a⟩ := s.positive
  exact ⟨⟨_,isOpen_lt continuous_const (continuous_gammaSum g h e)⟩,
    ⟨x,sum_positive g h e (Nat.succ_pos _) a⟩,fun _ i => i⟩

end ANNS.ChapterIII.Ohsawa.ClosedRange

