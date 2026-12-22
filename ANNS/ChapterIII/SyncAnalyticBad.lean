module

public import ANNS.ChapterIII.SyncBadGerm

/-! # ANNS III.2.71–72. Analyticity of the non-principal locus of any locally finitely generated ideal -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open CategoryTheory TopologicalSpace AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open ANNS.ChapterIII.Coherence
open scoped Topology Classical
open QuotientCoherence (germAt local_relations)

variable {R : LocRingSpC} {U : Opens R.space} {x : R.space}
    {I : DefiningIdeal R} {A : Type} [CommRing A] [IsLocalRing A]
    {ι : Type} [Fintype ι] {n : ℕ}

namespace PrincipalTest

/-- No reducedness, generic rank, purity or smoothness hypothesis. -/
theorem analytic_bad (h : IsComplexSpace R) (f : LocallyFinitelyGenerated I.asModule) :
    AnalyticSubset R (SurfaceDescent.bad I) := by
  apply Branches.analytic_all.mpr
  intro x
  obtain ⟨V,hx,m,v,hv⟩ := I.finite_iff.mp f x
  cases m with
  | zero =>
    have e : setGerm R x (SurfaceDescent.bad I) = setGerm R x ∅ := by
      apply setGerm_eq.mpr
      filter_upwards [V.isOpen.mem_nhds hx] with y hy
      refine ⟨fun g => (g ?_).elim,fun k => k.elim⟩
      rw [hv y hy,generatedAt,Set.range_eq_empty,Ideal.span_empty]
      infer_instance
    rw [e]
    exact Branches.analytic_bot h x
  | succ m =>
    rw [bad_germ hx v hv]
    exact germ_inter h _ fun i => germ_union h _ fun j => fails_analytic h hx (v j) (v i)

end PrincipalTest

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
