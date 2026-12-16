module

public import Oka.CutCoherent

/-! Compactness of restriction on a reduced chart by factoring it through a relatively compact ambient ball. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Montel
variable {X : Type} [TopologicalSpace X] {A : Functions X} {M : SheafOfModules.{0} A.R}
variable {U W L : Opens X} {I : Type} [Fintype I]
open Charts Metric
open scoped Charts Entire
namespace Place
variable (D : Place A U) {k : L ≤ U}



abbrev base := Entire.algebra D.V
abbrev smooth := Poly.smooth (Entire.domain D.V)
abbrev whole := Entire.Region D.V

def subtrace (O : Opens (Entire.domain D.V)) (k : L ≤ U)
    (h : ∀ x : L, (D.trace.j (Opens.inclusion k x)).val ∈ O) : Trace A L D.base O where
  j x := ⟨_,h x⟩
  pull b := by
    let j (p : L) : O := ⟨_,h p⟩
    obtain ⟨a,ha⟩ := D.pull k (functionOfSection (Entire.domain D.V) O b)
      (fun p => functionOfSection_analytic _ _ b _ ⟨(j p).val,(j p).property,rfl⟩)
    exact ⟨a,fun p => (ha p).trans (functionOfSection_value _ _ b (j p))⟩

theorem trace_res (O : Opens (Entire.domain D.V)) (k : L ≤ U)
    (h : ∀ x : L, (D.trace.j (Opens.inclusion k x)).val ∈ O) (b : Entire.E D.V) :
    ρ A.R k (D.trace.map b) = (D.subtrace O k h).map (ρ D.base.R le_top b) := by
  apply A.ext
  intro p
  rw [A.res,D.trace.ev,Trace.ev,D.base.res]
  rfl

include D in
theorem compact [Context A] (k : L ≤ U) (hc : IsCompact (closure (L : Set X)))
    (hi : closure (L : Set X) ⊆ U) :
    CompactMap (scalars A U) (scalars A L) (ρ A.R k) := by
  let f (x : closure (L : Set X)) := D.j ⟨x.val,hi x.property⟩
  let _ := isCompact_iff_compactSpace.mp hc
  have hf : Continuous f := D.cont.comp (continuous_subtypeVal.subtype_mk _)
  obtain ⟨r,hr⟩ := (isCompact_range hf).isBounded.subset_ball 0
  let O : Opens (Entire.domain D.V) := ⟨Subtype.val ⁻¹' ball 0 r,
    isOpen_ball.preimage continuous_subtypeVal⟩
  have h (x : L) : (D.trace.j (Opens.inclusion k x)).val ∈ O :=
    hr ⟨⟨x.val,subset_closure x.property⟩,rfl⟩
  let K : Compacts D.whole := ⟨_,(isCompact_closedBall (0 : D.V) r).image Entire.cont_point⟩
  have e : Inside (show O ≤ D.whole from le_top) K :=
    fun x => ⟨x.val.val,ball_subset_closedBall x.property,rfl⟩
  exact (hol_compact D.smooth _ K e).descend (D.trace.cont D.smooth)
    ((D.subtrace O k h).cont D.smooth) D.onto (D.trace_res O k h)

end Place

end Oka.Grauert.Cut
