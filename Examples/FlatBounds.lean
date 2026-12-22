import ANNSUedaBridge.BanachPrimitive
import ANNSUedaBridge.MetricCriterion

/-! ANNS IV.3.5–6, IV.3.8–9 and IV.6.14.
Bounds for primitives, weighted norms and detection by finite jets. -/

open ANNS.ChapterIV.JetTopology
open ANNS.ChapterIV.JetTopology.LinearTube
open ANNS.ChapterIV.JetTopology.LinearTube.LinearModel

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 6400

#check Best.Problem.C
#check Best.Flat.lemma_3_5
#check LinearModel.theorem_3_6
#check LinearModel.remark_3_8_disc
#check LinearModel.surface_formal_principle
#check LinearModel.theorem_3_6_weighted

-- For a continuous linear operator with closed range one can replace
-- the factor 2C of IV.3.5 by any K strictly larger than C.
section
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

example (D : E →L[ℂ] H) (hd : IsClosed (Set.range D)) {K : ℝ}
    (hk : (Best.coboundary D).C < K) (y : H) (hy : y ∈ Set.range D) :
    ∃ x : E, D x = y ∧ ‖x‖ ≤ K * ‖y‖ :=
  (Best.coboundary D).any_larger (Best.finite_of_closed D hd) hk y hy
end

open TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Line
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology

attribute [local instance] OrderedCech.has_ext

variable {X : TopCat.{0}} {B : ANNS.ChapterIII.ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
  (P : HolBundle.Presentation B V 1) (b : B.Pure 1)
  [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
  [Finite P.I] (h : P.IsUnitaryFlat) (l : PlaneCover P)
  (g : Good P.U) {a : Edges P.U Torus} (p : Represents P a)
  {w : X → ℝ} {R : ℝ}

-- FPLB is equivalent to an exponential estimate for actual primitives,
-- simultaneously for all positive degrees in a comparable length norm.
include h l g p in
example (e : Best.Flat.Comparable w R) :
    let _ := charted P b
    let _ := manifold P b
    ANNS.ChapterIV.SmoothCurve.Line.FPLB (center V) ↔
      Best.UniformEstimate (Best.Flat.problemWith B w a) := by
  let _ := charted P b
  let _ := manifold P b
  have u := Best.growth_iff (Best.Flat.problemWith B w a)
    (fun n _ => Best.Flat.metric_finite B (cover P) p.closed g e n)
  have v := Best.Flat.metric_iff B (cover P) p.closed g e
  exact (formal_principle_iff_growth P b h l g p).trans (v.symm.trans u)

-- For an infinite-order line of rate zero, no bounded real weight
-- restores an exponential family of estimates.
include g p in
example (o : ¬ IsOfFinAddOrder (line P)) (hz : alpha P h = 0)
    (f : X → ℝ) {K : ℝ} (k : 0 ≤ K) (hf : ∀ x, |f x| ≤ K) :
    ¬ Best.UniformEstimate (Best.Flat.problemWith B (fun x => Real.exp (f x)) a) := by
  intro hE
  have e := Best.Flat.of_bounded_weight k hf
  have v := Best.Flat.metric_iff B (cover P) p.closed g e
  have u := v.mp (Best.constants_of_estimate _ hE)
  have pos := ((growth_criterion P h g p).mp u).resolve_left o
  exact hz.symm.not_lt pos.2

-- For infinite order and positive rate, vanishing at every finite order
-- detects vanishing on a specified smaller disc from IV.3.8.
example (o : ¬ IsOfFinAddOrder (line P)) (i : ℕ) (x : HOne P (stageDisc i))
    {D : Opens ℂ} (s : Radial D) (H : Overlap.Inside (stageDisc i) D (alpha P h)) :
    let _ := charted P b
    let _ := manifold P b
    restrictOne P H.1 x = 0 ↔ ∀ μ, truncate P b h l μ (germ P i x) = 0 := by
  let _ := charted P b
  let _ := manifold P b
  exact (remark_3_8_disc P b h l o i x s H).trans
    (formal_iff_all P b h l (germ P i x))

end
