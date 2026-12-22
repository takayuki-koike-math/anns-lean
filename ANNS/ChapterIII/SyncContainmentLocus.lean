module

public import ANNS.ChapterIII.SyncMembershipGerm

/-! # ANNS III.2.71–72. Where a pair of coherent ideals fails to be nested -/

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

variable {J : DefiningIdeal R}

theorem containment_germ (hx : x ∈ U) (v : Fin n → Sections R.space U)
    (e : ∀ y (hy : y ∈ U), I.atPoint y = Ideal.span (range fun i => germAt R hy (v i))) :
    setGerm R x {y | ¬ I.atPoint y ≤ J.atPoint y} =
      setGerm R x (⋃ i, missed J (v i)) := by
  apply setGerm_eq.mpr
  filter_upwards [U.isOpen.mem_nhds hx] with y hy
  rw [e y hy,Ideal.span_le]
  constructor
  · intro b
    by_contra t
    apply b
    rintro _ ⟨i,rfl⟩
    exact by_contra fun g => t (mem_iUnion.mpr ⟨i,hy,g⟩)
  intro w s
  obtain ⟨i,_,b⟩ := mem_iUnion.mp w
  exact b (s (mem_range_self i))

/-- No reducedness or ambient smoothness is required. -/
theorem analytic_noncontainment (h : IsComplexSpace R)
    (hi : LocallyFinitelyGenerated I.asModule) (hj : LocallyFinitelyGenerated J.asModule) :
    AnalyticSubset R {y | ¬ I.atPoint y ≤ J.atPoint y} := by
  apply Branches.analytic_all.mpr
  intro x
  obtain ⟨U,hx,n,v,e⟩ := I.finite_iff.mp hi x
  rw [containment_germ hx v e]
  exact germ_union h _ fun i => missed_analytic h hx (v i) hj

theorem analytic_unequal (h : IsComplexSpace R)
    (hi : LocallyFinitelyGenerated I.asModule) (hj : LocallyFinitelyGenerated J.asModule) :
    AnalyticSubset R {y | I.atPoint y ≠ J.atPoint y} := by
  have e : {y | I.atPoint y ≠ J.atPoint y} =
      {y | ¬ I.atPoint y ≤ J.atPoint y} ∪ {y | ¬ J.atPoint y ≤ I.atPoint y} := by
    ext y
    simp only [mem_ofPred_eq,mem_union,ne_eq,le_antisymm_iff]
    tauto
  rw [e]
  apply Branches.analytic_all.mpr
  intro x
  exact (Branches.analytic_all.mp (analytic_noncontainment h hi hj) x).sup
    (Branches.analytic_all.mp (analytic_noncontainment h hj hi) x)

end PrincipalTest

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
