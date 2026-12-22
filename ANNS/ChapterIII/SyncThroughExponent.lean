module

public import ANNS.ChapterIII.SyncThroughAxes

/-! # ANNS III.2.71–72. The exact nilpotence exponent in the local ring at every point -/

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

theorem product_dvd_iff (p q : D) (s : Finset (Fin n)) (d e : Fin n → ℕ) :
    (∏ i ∈ s, axis p q i ^ d i) ∣ (∏ i ∈ s, axis p q i ^ e i) ↔
      ∀ i ∈ through p q s, d i ≤ e i := by
  constructor
  · intro b i hi
    have w : parameter q i ^ d i ∣ ∏ j ∈ s, axis p q j ^ e j := by
      rw [← axis_eq p q i (through_iff.mp hi).2]
      exact (Finset.dvd_prod_of_mem (fun j => axis p q j ^ d j)
        (through_iff.mp hi).1).trans b
    rw [pow_dvd_iff_le_emultiplicity,exponent_at _ _ _ _ _ hi,ENat.natCast_le_natCast] at w
    exact w
  intro h
  exact (recenter p q s d).dvd.trans ((Finset.prod_dvd_prod_of_dvd _ _
    (fun i hi => pow_dvd_pow _ (h i hi))).trans (recenter p q s e).symm.dvd)

theorem exponent_iff (p q : D) (s : Finset (Fin n)) (d : Fin n → ℕ) (m : ℕ) :
    (∏ i ∈ s, axis p q i) ^ m ∈ Ideal.span {∏ i ∈ s, axis p q i ^ d i} ↔
      (through p q s).sup d ≤ m := by
  rw [Ideal.mem_span_singleton,← Finset.prod_pow,product_dvd_iff,Finset.sup_le_iff]

variable {V W : Opens (model D).space} {J : DefiningIdeal (model D)}
    {p : D} {s : Finset (Fin n)} {d : Fin n → ℕ}

theorem stalk_bound (pos : ∀ i ∈ s, 0 < d i) (g : Generates J (powers p s d V))
    (q : D) (h : q ∈ V) (m : ℕ) :
    (radical J).atPoint q ^ m ≤ J.atPoint q ↔ (through p q s).sup d ≤ m := by
  have b := radical_generates pos g
  rw [b ⟨q,h⟩,g ⟨q,h⟩,germ_once,germ_powers,Ideal.span_singleton_pow,
    Ideal.span_singleton_le_iff_mem]
  exact exponent_iff _ _ _ _ _

theorem center_bound (pos : ∀ i ∈ s, 0 < d i) (g : Generates J (powers p s d V))
    (h : p ∈ V) (m : ℕ) : (radical J).atPoint p ^ m ≤ J.atPoint p ↔ s.sup d ≤ m := by
  rw [stalk_bound pos g p h,through_self]

end ReducedExceptional

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
