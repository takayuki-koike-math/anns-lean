module

public import ANNS.ChapterIII.EquationProducts

/-! # ANNS III.2.64. Weil equations with prescribed multiplicities at all local branches -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Principal

open AnalyticGeometry.Codimension LocalEquation Along Dimension
open scoped ENat

variable {F G : Family R}

theorem product_ne (h : IsComplexManifold R) (L : Weil.Divisor R) :
    NonvanishingGerms (positiveEquations h L) := by
  intro x
  let := ((corollary_2_5 h).2 x).2.1
  exact Finset.prod_ne_zero_iff.mpr fun P _ ↦ pow_ne_zero _ (equation_ne h P x)

theorem local_kronecker (h : IsComplexManifold R) {p : LocalRing R x}
    (hp : Prime p) {P : PrimeSet R} (hl : LiesOn P p) (Q : PrimeSet R) :
    emultiplicity p ((equation h Q).germ x) = if P = Q then 1 else 0 := by
  split
  · subst Q
    exact emult_one (generator_squarefree (hyper h P) (equation_span h P x)) hp
      ((lies_iff h P p).mp hl)
  rename_i he
  exact emultiplicity_eq_zero.mpr fun hd ↦ he (local_unique h hp hl ((lies_iff h Q p).mpr hd))

theorem local_product_order (h : IsComplexManifold R) (L : Weil.Divisor R)
    {p : LocalRing R x} (hp : Prime p) {P : PrimeSet R} (hl : LiesOn P p) :
    emultiplicity p (product h L x) = (L.val P).toNat := by
  let := ((corollary_2_5 h).2 x).2.1
  rw [product,VanishingOrder.emult_product hp]
  simp only [emultiplicity_pow hp,local_kronecker h hp hl]
  by_cases he : L.val P = 0
  · simp [mem_active,he]
  have hi : P ∈ active L x := mem_active.mpr ⟨he,point_mem hp hl⟩
  simp [hi]

theorem recover (h : IsComplexManifold R) (L : Weil.Divisor R) (P : PrimeSet R) :
    (zeroDivisor h (product_ne h L)).val P = (L.val P).toNat := by
  obtain ⟨x,hx⟩ := Weil.Component.nonempty P
  obtain ⟨p,hp,hl⟩ := exists_local_prime h (P := P) hx
  rw [local_amount h _ hp hl]
  change ((emultiplicity p (product h L x)).toNat : ℤ) = _
  rw [local_product_order h L hp hl,ENat.toNat_natCast]

theorem recover_effective (h : IsComplexManifold R) {L : Weil.Divisor R} (hl : Weil.Effective L) :
    zeroDivisor h (product_ne h L) = L :=
  Weil.ext fun P ↦ (recover h L P).trans (Int.toNat_of_nonneg (hl P))

theorem recover_signed (h : IsComplexManifold R) (L : Weil.Divisor R) :
    zeroDivisor h (product_ne h L) - zeroDivisor h (product_ne h (-L)) = L := by
  apply Weil.ext
  intro P
  change (zeroDivisor h (product_ne h L)).val P - (zeroDivisor h (product_ne h (-L))).val P = _
  rw [recover,recover]
  change ((L.val P).toNat : ℤ) - (-L.val P).toNat = L.val P
  omega

end Principal

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
