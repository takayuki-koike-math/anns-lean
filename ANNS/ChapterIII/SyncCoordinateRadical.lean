module

public import ANNS.ChapterIII.SyncCoordinateProduct

/-! # ANNS III.2.71–72. Full and reduced ideals on arbitrary opens of a monomial chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.Coherence OpenRestriction PointPrincipal Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion


open LocalBlowups
variable {R S T G J L M N P Q : LocRingSpC} {Z K : Set R.space}
    {π : T ⟶ R} {σ : S ⟶ R} {i : G ⟶ R} {q : J ⟶ G} {p : N ⟶ J} {r : M ⟶ N}
    {a : OrderedBlowups π Z} {U : Opens R.space} {t : ℚ} {l : List ℚ}
    {B C E : LowerSet ℚ}
open ANNS.ChapterII.SheafModules LocalCoordinates Principal Fractions Twist
open ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open scoped nonZeroDivisors
variable {A : DefiningIdeal R} {x : R.space} {n : ℕ} {D : Opens (H n)}

namespace ReducedExceptional

theorem on_open_le (A : DefiningIdeal R) (U : Opens R.space) :
    (A.onOpen U).radical ≤ (radical A).onOpen U := by
  rintro z ⟨m,hm⟩ p hp
  refine ⟨m,?_⟩
  rw [← map_pow]
  exact A.germ_mem hp hm

variable {V W : Opens (model D).space} {J : DefiningIdeal (model D)}
    {p : D} {s : Finset (Fin n)} {d : Fin n → ℕ}

theorem on_open (g : Generates J (powers p s d V)) (h : W ≤ V) :
    J.onOpen W = Ideal.span {powers p s d W} :=
  (g.on_open (regular _ _ _ _) h).trans (by rw [restrict_powers])

theorem once_on_open (pos : ∀ i ∈ s, 0 < d i) (g : Generates J (powers p s d V))
    (h : W ≤ V) : (radical J).onOpen W = Ideal.span {once p s W} := by
  have e := radical_generates pos g
  rw [once_eq] at e ⊢
  exact on_open e h

theorem uniform_power (p : D) (s : Finset (Fin n)) (d : Fin n → ℕ) (W : Opens (model D).space) :
    (once p s W) ^ (s.sup d) ∈ Ideal.span {powers p s d W} := by
  rw [Ideal.mem_span_singleton,once,powers,← Finset.prod_pow]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i hi => pow_dvd_pow _ (Finset.le_sup hi)

/-- Equality with the radical of sections uses one exponent for the whole
chart, even for a noncompact disconnected subopen W. -/
theorem sections_radical (pos : ∀ i ∈ s, 0 < d i) (g : Generates J (powers p s d V))
    (h : W ≤ V) : (radical J).onOpen W = (J.onOpen W).radical := by
  apply le_antisymm _ (on_open_le J W)
  rw [once_on_open pos g h,Ideal.span_singleton_le_iff_mem,on_open g h]
  exact ⟨s.sup d,uniform_power _ _ _ _⟩

end ReducedExceptional

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
