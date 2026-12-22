module

public import ANNS.ChapterIII.OhsawaPositiveSomewhere

/-! # ANNS III.2.196. Vanishing of top holomorphic degree for a semipositive line metric positive at one point. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2890000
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
variable [SigmaCompactSpace X] [T2Space X] {b : A.Pure n}
variable [MeasurableSpace X] [BorelSpace X]
variable (g : Fundamental.Metric b) (h : P.Metric)
variable {φ : X → ℝ} {W : Opens X}
open Nadel
open Fundamental.Metric (PshExhaustion)

theorem primitive_of_positive_somewhere [PreconnectedSpace X]
    (hc : g.Complete) (kg : g.Kahler) (s : PshExhaustion A φ)
    (k : PositiveSomewhere b h) (e : q+1 ≤ n)
    [FiniteDimensional ℂ (Dol P n (q+1))]
    (z : P.Form ⊤ n (q+1)) (hz : P.dbar ⊤ n (q+1) z = 0) :
    ∃ u, P.dbar ⊤ n q u = z := by
  obtain ⟨_,d,v,t⟩ := damp_smooth_l2 g h s z
  have c := k.damped h d
  obtain ⟨U,hu,i⟩ := c.open_set g _ e
  exact smooth_top g (dampMetric h d) hc kg (top_bounds g _ e)
    (fun x => sum_nonnegative g _ e (c.nonneg x)) hu i hz t

omit [MeasurableSpace X] [BorelSpace X] in
theorem vanish_top [PreconnectedSpace X] (kg : g.Kahler) (s : StrictEnd A φ)
    (E : HolBundle.Object A 1) (m : E.data.Metric) (k : PositiveSomewhere b m)
    (e : q+1 ≤ n) : Subsingleton (Dol E.data n (q+1)) := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  have := s.finite_dol b E n (Nat.succ_pos q)
  obtain ⟨g',hc,hg⟩ := g.complete_of_exhaustion s.toPshExhaustion kg
  apply subsingleton_of_primitives
  exact primitive_of_positive_somewhere g' m hc hg s.toPshExhaustion k e

end ANNS.ChapterIII.Ohsawa.ClosedRange
