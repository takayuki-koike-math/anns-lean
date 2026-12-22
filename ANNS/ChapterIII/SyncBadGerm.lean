module

public import ANNS.ChapterIII.SyncDivisibilityGerms
public import ANNS.ChapterIII.SurfaceLocusUpper

/-! # ANNS III.2.71–72. The non-principal germ as an intersection of unions of analytic germs -/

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

theorem germ_union (h : IsComplexSpace R) (v : Fin n → Set R.space)
    (b : ∀ i, Branches.Analytic R x (setGerm R x (v i))) :
    Branches.Analytic R x (setGerm R x (⋃ i, v i)) := by
  induction n with
  | zero =>
    rw [Set.iUnion_of_empty]
    exact Branches.analytic_bot h x
  | succ n ih =>
    have e : (⋃ i, v i) = v 0 ∪ ⋃ i : Fin n, v i.succ := by
      ext y
      simp only [mem_iUnion,mem_union,Fin.exists_fin_succ]
    rw [e]
    exact (b 0).sup (ih (fun j => v j.succ) fun j => b j.succ)

theorem germ_inter (h : IsComplexSpace R) (v : Fin n → Set R.space)
    (b : ∀ i, Branches.Analytic R x (setGerm R x (v i))) :
    Branches.Analytic R x (setGerm R x (⋂ i, v i)) := by
  induction n with
  | zero =>
    rw [Set.iInter_of_empty]
    exact Branches.analytic_top h x
  | succ n ih =>
    have e : (⋂ i, v i) = v 0 ∩ ⋂ i : Fin n, v i.succ := by
      ext y
      simp only [mem_iInter,mem_inter_iff,Fin.forall_fin_succ]
    rw [e]
    exact Branches.Analytic.inf h (b 0) (ih (fun j => v j.succ) fun j => b j.succ)

theorem bad_germ (hx : x ∈ U) [Nonempty (Fin n)] (v : Fin n → Sections R.space U)
    (hv : ∀ y (hy : y ∈ U), I.atPoint y = Ideal.span (range fun i => germAt R hy (v i))) :
    setGerm R x (SurfaceDescent.bad I) =
      setGerm R x (⋂ i, ⋃ j, fails (R := R) (v j) (v i)) := by
  apply setGerm_eq.mpr
  filter_upwards [U.isOpen.mem_nhds hx] with y hy
  change (¬ (I.atPoint y).IsPrincipal) ↔ _
  rw [hv y hy,principal_iff]
  constructor
  · intro g
    refine mem_iInter.mpr fun i => ?_
    have b : ¬ ∀ j, germAt R hy (v i) ∣ germAt R hy (v j) := fun e => g ⟨i,e⟩
    obtain ⟨j,r⟩ := not_forall.mp b
    exact mem_iUnion.mpr ⟨j,hy,r⟩
  rintro g ⟨i,e⟩
  obtain ⟨j,_,b⟩ := mem_iUnion.mp (mem_iInter.mp g i)
  exact b (e j)

end PrincipalTest

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
