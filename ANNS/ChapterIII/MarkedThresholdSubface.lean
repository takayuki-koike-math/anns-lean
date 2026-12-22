module

public import ANNS.ChapterIII.MarkedExceptionalLog

/-! # ANNS III.2.71–72. Every subface of an incidence set is realized on the original space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat

open SurfaceDescent Monomial
namespace Threshold
variable {D : ι → Set R.space} {C : Finset ι} {u : ι → ℕ} {i : ι}
    {A : FiniteIdeal R} {E : Faces ι}
variable [Fintype ι]
variable {v t : ι → ℕ} {h : Boundary D} {N : FiniteIdeal R}

theorem move_many (q : Ω) {W : Set Ω} (ho : IsOpen W) (hq : q ∈ W)
    (C : Finset (Fin m)) :
    ∃ z ∈ W, (∀ j ∈ C, z.val j ≠ 0) ∧ ∀ j ∉ C, z.val j = q.val j := by
  induction C using Finset.induction_on with
  | empty => exact ⟨q,hq,fun _ hv => (Finset.notMem_empty _ hv).elim,fun _ _ => rfl⟩
  | @insert i C hi ih =>
    obtain ⟨p,hp,v,t⟩ := ih
    obtain ⟨z,hz,e,w⟩ := move_one (Ω := Ω) p ho hp i
    refine ⟨z,hz,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj'
      · exact e
      have ne : j ≠ i := by rintro rfl; exact hi hj'
      rw [w j ne]
      exact v _ hj'
    intro j hj
    simp only [Finset.mem_insert,not_or] at hj
    exact (w j hj.1).trans (t j hj.2)

theorem subface (h : Boundary D) (x : R.space) (C : Finset ι)
    (e : C ⊆ active D x) : ∃ y, active D y = C := by
  obtain ⟨a⟩ := h.charts x
  let P : Finset (Fin a.dim) := Finset.univ.filter fun j =>
    ∃ i : through D x, i.val ∉ C ∧ a.slot i = j
  obtain ⟨z,_,v,t⟩ := move_many (Ω := a.dom) a.p isOpen_univ (mem_univ _) P
  refine ⟨a.map.val.base z,?_⟩
  ext i
  change i ∈ (active D (a.map.val.base z) : Set ι) ↔ i ∈ C
  rw [active_eq]
  change a.map.val.base z ∈ D i ↔ _
  rw [a.plane]
  constructor
  · rintro ⟨hi,he⟩
    by_contra u
    exact v _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨⟨i,hi⟩,u,rfl⟩⟩) he
  intro hi
  have j : x ∈ D i := (active_eq D x).le (e hi)
  refine ⟨j,?_⟩
  have out : a.slot ⟨i,j⟩ ∉ P := by
    intro u
    obtain ⟨k,hk,he⟩ := (Finset.mem_filter.mp u).2
    obtain rfl := a.slot.injective he
    exact hk hi
  rw [t _ out,a.zero]
  rfl

theorem isolated (h : Boundary D) (e : (D i).Nonempty) : ∃ y, active D y = {i} := by
  obtain ⟨x,hx⟩ := e
  apply subface h x
  exact Finset.singleton_subset_iff.mpr (show i ∈ (active D x : Set ι) from (active_eq D x).ge hx)


end Threshold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
