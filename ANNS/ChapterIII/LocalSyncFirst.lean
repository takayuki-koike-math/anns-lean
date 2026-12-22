module

public import ANNS.ChapterIII.LocalSyncRecurrence
public import ANNS.ChapterIII.LocalSyncSequence

/-! # III.2.72. Synchronizing adjacent smoothings before principalization -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.FiniteTests

open CategoryTheory TopologicalSpace AlgebraicGeometry Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open Modification IdentityGluing OpenRestriction Reduction Cartier Cartier.Pullback
open StrictBlowup.Descent
open scoped Classical
attribute [local instance] OpenLift.incl_open Chart.opened

open Marked Marked.Synchronization
attribute [local instance] Square.immersion
variable {R S T L G N Q P B : LocRingSpC} {n m k l : ℕ}
  {π : T ⟶ R} {ρ : L ⟶ S} {i : G ⟶ R} {j : G ⟶ S}
  {r : Route π k} {s : Route ρ l} {a : Pairs R S}

variable {C D : LocalBlowups.Chart (singular R)}

/-- Convert a common square to an inclusion of modification charts. -/
theorem chart_inclusion {P : LocRingSpC} {q : P ⟶ G} {u : G ⟶ C.base}
    (a : Square u q C.proj) {v : G ⟶ R} (hv : LocallyRingedSpace.IsOpenImmersion v.val)
    (w : Over q (v.val.base ⁻¹' singular R)) (e : v = u ≫ C.incl) :
    (LocalBlowups.Chart.mk G P v q hv w).Included C := by
  subst v
  refine ⟨a.lift,a.immersion,?_,?_⟩
  · change a.lift ≫ C.proj ≫ C.incl = q ≫ u ≫ C.incl
    rw [← Category.assoc,a.comm,Category.assoc]
  rw [a.full]
  ext z
  exact ⟨fun ⟨x,hx⟩ => ⟨x,congrArg C.incl.val.base hx⟩,
    fun ⟨x,hx⟩ => ⟨x,(embedding C.incl).injective hx⟩⟩

theorem MatchedAt.common {x : R.space} (m : MatchedAt C D x) :
    ∃ A : LocalBlowups.Chart (singular R), x ∈ A.region ∧ A.Included C ∧ A.Included D := by
  obtain ⟨G,i,j,hi,hj,e,b,k,l,r,s,a,v,w,t,z⟩ := m
  obtain ⟨P,q,⟨M⟩,⟨N⟩⟩ := synchronized_squares z v w t
  have pr := OpenRestriction.modification M C.proper
  let A : LocalBlowups.Chart (singular R) :=
    ⟨G,P,i ≫ C.incl,q,comp_open i C.incl,pr⟩
  exact ⟨A,b,chart_inclusion M A.opened A.proper rfl,chart_inclusion N A.opened A.proper e⟩

/-- No assumption of simple normal crossings or invertibility is needed
on either of the smoothings at this stage. -/
theorem included_matched (h : IsComplexSpace R) (hr : Reduced R) (b : C.region ≤ D.region)
    (u : ∀ x ∈ C.region, x ∈ singular R → MatchedAt C D x) : C.Included D := by
  apply LocalBlowups.Chart.included_of_common
  intro x hx
  by_cases t : x ∈ singular R
  · exact (u x hx t).common
  let U := C.region ⊓ outside (SingularLocus.analytic h)
  have e : (U : Set R.space) ∩ singular R = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ a => a.1.2 a.2
  obtain ⟨A,_,p⟩ := on_region h hr U (by rw [e,closure_empty]; exact isCompact_empty)
  have z : A.region ≤ C.region := p.le.trans inf_le_left
  have w : ∀ y ∈ A.region, y ∉ singular R := fun _ q => (p.le q).2
  exact ⟨A,p.ge ⟨hx,t⟩,Chart.included_off z w,Chart.included_off (z.trans b) w⟩

theorem smooth_adjacent (h : IsComplexSpace R) (hr : Reduced R)
    (F : ℕ → LocalBlowups.Chart (singular R)) (cover : Covers F)
    (smooth : ∀ n, Smoothing (F n).proj)
    (step : ∀ n, (F n).region ≤ (F (n+1)).region)
    (matchAt : ∀ n, ∀ x ∈ (F n).region, x ∈ singular R → MatchedAt (F n) (F (n+1)) x) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Smoothing π ∧ Restricts π F := by
  have nested {i j : ℕ} (p : i ≤ j) : (F i).Included (F j) := by
    induction p with
    | refl => exact Chart.Included.refl _
    | @step j _ ih => exact ih.trans (included_matched h hr (step j) (matchAt j))
  have b : LocalBlowups.Compatible F :=
    fun i j => ⟨max i j,nested (le_max_left _ _),nested (le_max_right _ _)⟩
  exact b.smoothing h hr cover smooth

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.FiniteTests
