module

public import ANNS.ChapterIII.OhsawaSmoothPrimitive
public import ANNS.ChapterIII.OhsawaDenseTests
public import ANNS.ChapterIII.NadelGraphComparison

/-! # ANNS III.2.196. Semipositive curvature strictly positive on an open set and a smooth primitive. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2940000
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

theorem smooth_of_dense (hc : g.Complete) [FiniteDimensional ℂ (Dol P p (q+1))]
    {z : P.Form ⊤ p (q+1)} (hz : P.dbar ⊤ p (q+1) z = 0)
    {v : L2Forms g h p (q+1)}
    (he : asDistribution g h p (q+1) v = P.embedForm ⊤ p (q+1) z)
    (t : Hartogs.TestExact g h p q) : ∃ w, P.dbar ⊤ p q w = z := by
  have hv : (v,0) ∈ (Hodge.dolbeault g h p (q+1)).graph := by
    apply Nadel.current_graph g h
    rw [he,P.embedForm_dbar,hz,map_zero,map_zero]
  exact smooth_of_approximation g h hc hz hv he (t (graph_zero.mp hv))

theorem smooth_top [PreconnectedSpace X] (hc : g.Complete) (kg : g.Kahler)
    [FiniteDimensional ℂ (Dol P n (q+1))] {d : X → ℝ}
    (w : Bounds g h n (q+1) d) (r : ∀ x, 0 ≤ d x)
    (hw : (W : Set X).Nonempty) (hd : ∀ x ∈ W, 0 < d x)
    {z : P.Form ⊤ n (q+1)} (hz : P.dbar ⊤ n (q+1) z = 0)
    {v : L2Forms g h n (q+1)}
    (he : asDistribution g h n (q+1) v = P.embedForm ⊤ n (q+1) z) :
    ∃ u, P.dbar ⊤ n q u = z :=
  smooth_of_dense g h hc hz he (Hartogs.exact_of_harmonic_zero g hc
    (fun _ => Hartogs.kernel_zero g hc kg w r hw hd))

end ANNS.ChapterIII.Ohsawa.ClosedRange

