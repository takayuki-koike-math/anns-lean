module

public import ANNS.ChapterIII.OhsawaClosedDistribution
public import ANNS.ChapterIII.DolbeaultInclusionIso

/-! # ANNS III.2.196. Approximation by compact tests gives an actual primitive current. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2630000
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
    [TopologicalSpace (Bundle.TotalSpace (H r) V)]
variable {P : Presentation A V r}
open ANNS.NonnegativeCohomology Dolbeault
variable [SigmaCompactSpace X] [T2Space X] {b : A.Pure n}
variable [MeasurableSpace X] [BorelSpace X]
variable (g : Fundamental.Metric b) (h : P.Metric)

theorem distribution_primitive (hc : g.Complete) [FiniteDimensional ℂ (DolK P p (q+1))]
    {z : L2Forms g h p (q+1)}
    (hz : (z,0) ∈ (Hodge.dolbeault g h p (q+1)).graph)
    (e : z ∈ ((embed g h p (q+1)).comp (testD P p q)).range.topologicalClosure) :
    ∃ u, P.currentDbar ⊤ p q u = asDistribution g h p (q+1) z := by
  let K := (Hodge.dolbeault g h p (q+1)).ker
  let S := {x : K | ∃ u, P.currentDbar ⊤ p q u = asDistribution g h p (q+1) x.val}
  have j : (⟨z,graph_zero.mp hz⟩ : K) ∈ closure S := by
    rw [closure_subtype]
    change z ∈ closure (((embed g h p (q+1)).comp (testD P p q)).range : Set _) at e
    refine closure_mono ?_ e
    rintro _ ⟨t,rfl⟩
    have m := smooth_in_domain g h t
    have k : embed g h p (q+1) (testD P p q t) ∈ K :=
      dolbeault_complex g h p q (by
        obtain ⟨v,_,f⟩ := (LinearPMap.mem_graph_iff _).mp m
        exact ⟨v,f⟩)
    refine ⟨⟨_,k⟩,⟨asDistribution g h p q (embed g h p q t),?_⟩,rfl⟩
    exact distribution_graph g h hc m
  rw [show closure S = S from (closed_distribution_exact g h hc p q).closure_eq] at j
  exact j

omit [MeasurableSpace X] [BorelSpace X] in
theorem finite_current_cohomology {φ : X → ℝ} (s : StrictEnd A φ) (b : A.Pure n)
    (E : HolBundle.Object A r) (p q : ℕ) : FiniteDimensional ℂ (DolK E.data p (q+1)) := by
  have := s.finite_dol b E p (Nat.succ_pos q)
  exact Module.Finite.equiv (toCurrents E.data b p (q+1))

end ANNS.ChapterIII.Ohsawa.ClosedRange

