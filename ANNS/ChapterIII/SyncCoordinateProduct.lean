module

public import ANNS.ChapterIII.SyncCoordinatePrimes

/-! # ANNS III.2.71–72. The same monomial on every smaller open of an adapted chart -/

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

variable {V W : Opens (model D).space}

def powers (p : D) (s : Finset (Fin n)) (d : Fin n → ℕ) (V : Opens (model D).space) :
    Sections (model D).space V :=
  ∏ i ∈ s, (LocalEquation.cut (show V ≤ ⊤ from le_top) (coordSection p i)) ^ d i

def once (p : D) (s : Finset (Fin n)) (V : Opens (model D).space) :
    Sections (model D).space V :=
  ∏ i ∈ s, LocalEquation.cut (show V ≤ ⊤ from le_top) (coordSection p i)

theorem once_eq (p : D) (s : Finset (Fin n)) (V : Opens (model D).space) :
    once p s V = powers p s (fun _ => 1) V := by
  simp only [powers,once,pow_one]

theorem restrict_powers (p : D) (s : Finset (Fin n)) (d : Fin n → ℕ) (h : W ≤ V) :
    LocalEquation.cut h (powers p s d V) = powers p s d W := by
  rw [powers,powers,map_prod]
  simp only [map_pow,cut_cut]

theorem germ_powers (p : D) (s : Finset (Fin n)) (d : Fin n → ℕ)
    (q : D) (h : q ∈ V) :
    QuotientCoherence.germAt (model D) h (powers p s d V) = ∏ i ∈ s, axis p q i ^ d i := by
  rw [powers,map_prod]
  simp only [map_pow,germ_cut]
  rfl

theorem germ_once (p : D) (s : Finset (Fin n)) (q : D) (h : q ∈ V) :
    QuotientCoherence.germAt (model D) h (once p s V) = ∏ i ∈ s, axis p q i := by
  rw [once_eq,germ_powers]
  simp only [pow_one]

theorem regular (p : D) (s : Finset (Fin n)) (d : Fin n → ℕ) (V : Opens (model D).space) :
    LocalEquation.Regular (model D) (powers p s d V) := by
  intro q
  obtain ⟨_,hd,_⟩ := (corollary_2_5 (example_2_3_domain D)).2 q.val
  rw [mem_nonZeroDivisors_iff_ne_zero,germ_powers]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply pow_ne_zero
  exact (unit_or_prime p q.val i).elim (fun u => u.ne_zero) fun h => h.ne_zero

theorem radical_generates {J : DefiningIdeal (model D)} {p : D}
    {s : Finset (Fin n)} {d : Fin n → ℕ} (pos : ∀ i ∈ s, 0 < d i)
    (g : Generates J (powers p s d V)) : Generates (radical J) (once p s V) := by
  intro q
  rw [radical_stalk,g q,germ_powers,germ_once]
  exact radical_axes p q.val s d pos

end ReducedExceptional

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
