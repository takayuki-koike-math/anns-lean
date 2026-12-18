module

public import ANNS.ChapterIII.BranchOrder

/-! # ANNS III.2.62. Point independence, independence of local equations and products -/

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

namespace Along

open AnalyticGeometry.Codimension LocalEquation VanishingOrder
open scoped ENat

variable {F : Family R}

theorem order_mono {S : Type} [CommRing S] {I J : Ideal S} (h : I ≤ J) (b : S) :
    order I b ≤ order J b := by
  have hp (n : ℕ) : I ^ n ≤ J ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_succ];exact Ideal.mul_mono ih h
  exact iSup₂_le fun n he ↦ le_order.mpr (hp n he)

theorem stalk_order (ha : Hypersurface R A) (hi : Components.Irreducible R A)
    (F : Family R) (hx : x ∈ A) :
    order ((vanishing R A).atPoint x) (F.germ x) = exponent A F := by
  obtain ⟨Q,hq⟩ := has_branch ha hx
  exact le_antisymm ((order_mono (Branches.germ_antitone x hq.2.1) _).trans
    (branch_order ha hi F hx hq).le) (exponent_le F hx)

theorem definition_2_62 (ha : Hypersurface R A) (hi : Components.Irreducible R A)
    (F : Family R) (hx : x ∈ A) {a : LocalRing R x}
    (ht : (vanishing R A).atPoint x = Ideal.span {a}) :
    emultiplicity a (F.germ x) = exponent A F := by
  rw [← order_principal,← ht,stalk_order ha hi F hx]

theorem equation_order (ha : Hypersurface R A) (hi : Components.Irreducible R A)
    (F : Family R) {t : Sections R.space U}
    (ht : Generates (vanishing R A) t) (p : U) (hp : p.val ∈ A) :
    emultiplicity (germAt R p.property t) (F.germ p.val) = exponent A F :=
  definition_2_62 ha hi F hp (ht p)

theorem exponent_mul (ha : Hypersurface R A) (hi : Components.Irreducible R A)
    (F G : Family R) : exponent A (F.mul G) = exponent A F + exponent A G := by
  obtain ⟨x,hx⟩ := hi.1
  let := ((corollary_2_5 ha.1).2 x).2.1
  obtain ⟨Q,hq⟩ := has_branch ha hx
  obtain ⟨p,hp,he⟩ := Branches.prime_equation ha hx hq
  have hd : (vanishing R A).atPoint x ≤ Ideal.span {p} :=
    he ▸ Branches.germ_antitone x hq.2.1
  rw [← prime_order ha hi _ hx hp hd,← prime_order ha hi F hx hp hd,
    ← prime_order ha hi G hx hp hd]
  exact emultiplicity_mul hp

theorem zero_germ_iff (ha : Hypersurface R A) (hi : Components.Irreducible R A)
    (F : Family R) (hx : x ∈ A) : F.germ x = 0 ↔ exponent A F = ⊤ := by
  rw [← stalk_order ha hi F hx]
  let := ((corollary_2_5 ha.1).2 x).1
  exact (order_top ((vanishing R A).mem_support.mp ((support_vanishing ha.2.1).ge hx))).symm

end Along

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
