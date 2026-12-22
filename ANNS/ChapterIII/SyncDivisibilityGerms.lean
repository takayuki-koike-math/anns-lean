module

public import ANNS.ChapterIII.SyncLocalPrincipal

/-! # ANNS III.2.71–72. Analytic equations for failure of divisibility, including zero divisors -/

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

theorem fails_iff {v : Fin 2 → A} {b : ι → Fin 2 → A}
    (g : QuotientCoherence.Generates v b) :
    ¬ v 1 ∣ v 0 ↔ ∀ j, ¬ IsUnit (b j 0) := by
  constructor
  · intro d j u
    apply d
    apply u.dvd_mul_right.mp
    have e := g.relations j
    rw [Fin.sum_univ_two] at e
    rw [mul_comm,eq_neg_of_add_eq_zero_left e]
    exact dvd_neg.mpr (dvd_mul_left _ _)
  rintro h ⟨w,hw⟩
  obtain ⟨c,hc⟩ := g.spans ![1,-w] (by
    rw [Fin.sum_univ_two]
    change 1 * v 0 + -w * v 1 = 0
    rw [hw]
    ring)
  have e : ∑ j, c j * b j 0 = 1 := hc 0
  obtain ⟨j,u⟩ := unit_term (show IsUnit (∑ j, c j * b j 0) by rw [e]; exact isUnit_one)
  exact h j (isUnit_of_mul_isUnit_right u)

def fails (f g : Sections R.space U) : Set R.space :=
  {x | ∃ h : x ∈ U, ¬ germAt R h g ∣ germAt R h f}

theorem fails_analytic (h : IsComplexSpace R) (hx : x ∈ U) (f g : Sections R.space U) :
    Branches.Analytic R x (setGerm R x (fails (R := R) f g)) := by
  obtain ⟨V,i,m,L,fl,b,hb⟩ := local_relations h.coherent ![f,g] hx
  let e := Fintype.equivFin L
  apply Branches.equations_iff.mpr
  refine ⟨V,m,Fintype.card L,fun j => b (e.symm j) 0,?_⟩
  intro y
  have z : ¬ germAt R (i y.property) g ∣ germAt R (i y.property) f ↔
      ∀ j, ¬ IsUnit (germAt R y.property (b j 0)) := fails_iff (hb y y.property)
  constructor
  · rintro ⟨u,t⟩ j
    exact (R.value_eq_zero y _).mpr (z.mp t _)
  intro w
  refine ⟨i y.property,z.mpr fun j => ?_⟩
  apply (R.value_eq_zero y _).mp
  simpa only [e.symm_apply_apply] using w (e j)

end PrincipalTest

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
