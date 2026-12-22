module

public import ANNS.ChapterIII.SyncMembershipTest

/-! # ANNS III.2.71–72. Analyticity of the germwise nonmembership locus -/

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

def missed (I : DefiningIdeal R) (f : Sections R.space U) : Set R.space :=
  {y | ∃ h : y ∈ U, germAt R h f ∉ I.atPoint y}

theorem missed_analytic (h : IsComplexSpace R) (hx : x ∈ U) (f : Sections R.space U)
    (hi : LocallyFinitelyGenerated I.asModule) :
    Branches.Analytic R x (setGerm R x (missed I f)) := by
  obtain ⟨V,hv,n,v,e⟩ := I.finite_iff.mp hi x
  let W := U ⊓ V
  let a := LocalEquation.cut (show W ≤ U from inf_le_left) f
  let c (i : Fin n) := LocalEquation.cut (show W ≤ V from inf_le_right) (v i)
  let w : Fin (n+1) → Sections R.space W := Fin.cons a c
  obtain ⟨Y,r,m,L,fl,b,hb⟩ := local_relations h.coherent w (show x ∈ W from ⟨hx,hv⟩)
  let d := Fintype.equivFin L
  apply Branches.equations_iff.mpr
  refine ⟨Y,m,Fintype.card L,fun j => b (d.symm j) 0,?_⟩
  intro y
  have hy : y.val ∈ W := r y.property
  have z : germAt R hy.1 f ∉ I.atPoint y.val ↔
      ∀ j, ¬ IsUnit (germAt R y.property (b j 0)) := by
    have t := membership_iff (hb y y.property)
    rw [e y hy.2]
    simpa only [w,Fin.cons_zero,Fin.cons_succ,a,c,LocalEquation.germ_cut,
      generatedAt] using t
  constructor
  · rintro ⟨_,t⟩ j
    exact (R.value_eq_zero y _).mpr (z.mp t _)
  intro g
  refine ⟨hy.1,z.mpr fun j => ?_⟩
  apply (R.value_eq_zero y _).mp
  simpa only [d.symm_apply_apply] using g (d j)

end PrincipalTest

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
