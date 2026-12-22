module

public import ANNS.ChapterIII.CurveTraceDegree
public import ANNS.ChapterIII.IntersectionCycleIntegral
public import ANNS.ChapterIII.CurveNormalizedIntersection

/-! # ANNS III.2.142, (198)–(199). Evaluating a signed geometric current on the actual curvature -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

open HolBundle Picard.Curve
variable {X : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X}

open Presentation MeasureTheory CurveMass Integration.Source ChernProduct

open Weil DivisorCurrent
variable (a : A.Pure 2) (C : Centers A.manifold (DivisorMetric.chartDim a))
    (K : CompactExhaustion X) (D : Cycle A.object) (r : Resolver A.object)
    {T₀ : StrongDual ℂ (Test A.manifold (DivisorMetric.chartDim a) C K 2)}
    (L : HolBundle.Object A 1) (g : L.data.Metric)

theorem prime_eval (P : Component A.object) (hc : IsCompact P.val)
    (ht : IsIntegral A.manifold (DivisorMetric.chartDim a) C K P.val 1 T₀)
    (w : Test A.manifold (DivisorMetric.chartDim a) C K 2)
    (he : ∀ x ∈ P.val,field A.manifold (DivisorMetric.chartDim a) C w.val x =
      field A.manifold (DivisorMetric.chartDim a) C (curvatureForm a C L g) x) :
    T₀ w = ((primeBranch A.manifold (A.pure_iff.mpr a) r P hc).degree (Line.cl L) : ℂ) := by
  let s := r P hc
  have hp := dim_prime A.manifold (A.pure_iff.mpr a) P
  rw [ht.eq_current s (s.pure hp)]
  exact (s.along_eq_current A.manifold (DivisorMetric.chartDim a) (s.pure hp) C K
    (curvatureForm a C L g) (compact_trace _ _ _ hc _) P.property.1 w
      (fun x hx => (he x hx).symm)).symm.trans
        (trace_degree a C s P.property.1 P.property.2.1 hc hp L g)

theorem signed_eval
    (ht : IsDivisorIntegral A.manifold (DivisorMetric.chartDim a) C K D.val T₀)
    (w : Test A.manifold (DivisorMetric.chartDim a) C K 2)
    (he : ∀ x ∈ Weil.support D.val,field A.manifold (DivisorMetric.chartDim a) C w.val x =
      field A.manifold (DivisorMetric.chartDim a) C (curvatureForm a C L g) x) :
    T₀ w = (linePair A.manifold (A.pure_iff.mpr a) r D (Line.cl L) : ℂ) := by
  obtain ⟨F,hF,rfl⟩ := ht
  rw [F.total_apply,linePair_sum,Int.cast_sum,
    tsum_eq_sum (s:=active D.val D.compact) (fun P h => by
      rw [not_ne_iff.mp (mt (mem_active _ _ P).mpr h),Int.cast_zero,zero_mul])]
  refine Finset.sum_congr rfl fun P hp => ?_
  have hc := active_compact D P hp
  have hn := (mem_active _ _ P).mp hp
  rw [Int.cast_mul,componentDegree,dite_eq_left hc]
  exact congrArg ((D.val.val P:ℂ) * ·) (prime_eval a C K r L g P hc
    (hF.integral P hn) w (fun x hx => he x ⟨P,hn,hx⟩))

theorem signed_cut
    (ht : IsDivisorIntegral A.manifold (DivisorMetric.chartDim a) C K D.val T₀)
    (χ : Cutoff A.manifold (DivisorMetric.chartDim a) (Weil.support D.val)) :
    T₀ (Cut A.manifold (DivisorMetric.chartDim a) C K χ (curvatureForm a C L g)) =
      (linePair A.manifold (A.pure_iff.mpr a) r D (Line.cl L) : ℂ) :=
  signed_eval a C K D r L g ht _ fun _ hx => (cut_near _ _ _ _ _ _ hx).self_of_nhds


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection