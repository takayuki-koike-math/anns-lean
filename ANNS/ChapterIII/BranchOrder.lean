module

public import ANNS.ChapterIII.ResidualCoprime
public import ANNS.ChapterIII.StalkMultiplicity

/-! # ANNS III.2.62. Every prime branch of an irreducible hypersurface has the same multiplicity -/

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

theorem prime_order (ha : Hypersurface R A) (hi : Components.Irreducible R A)
    (F : Family R) (hx : x ∈ A) {p : LocalRing R x} (hp : Prime p)
    (hd : (vanishing R A).atPoint x ≤ Ideal.span {p}) :
    emultiplicity p (F.germ x) = exponent A F := by
  let := ((corollary_2_5 ha.1).2 x).2.1
  by_cases he : exponent A F = ⊤
  · rw [(exponent_eq_top ha).mp he x hx,he]
    exact ENat.eq_of_forall_natCast_le_iff fun k ↦ by rw [← pow_dvd_iff_le_emultiplicity];simp
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp he
  obtain ⟨U,hu,t,g,ht,hg⟩ := (le_exponent.mp hk.le).local_factor ha x
  let y : U := ⟨x,hu⟩
  have hs := generator_squarefree ha (ht y)
  have hq : p ∣ germAt R hu t :=
    Ideal.mem_span_singleton.mp (hd ((ht y).ge (Ideal.subset_span (mem_singleton _))))
  have hr : ¬ p ∣ germAt R hu g := fun h ↦
    hp.not_isUnit (hg.coprime ha hi hk.symm ht y hq h)
  rw [emult_associated p (hg y),emultiplicity_mul hp,emultiplicity_pow hp,
    emult_one hs hp hq,emultiplicity_eq_zero.mpr hr,mul_one,add_zero,hk]

theorem branch_order (ha : Hypersurface R A) (hi : Components.Irreducible R A)
    (F : Family R) (hx : x ∈ A) {Q : SetGerm R x}
    (hq : Branches.Component R x (setGerm R x A) Q) :
    order (germIdeal R x Q) (F.germ x) = exponent A F := by
  obtain ⟨p,hp,he⟩ := Branches.prime_equation ha hx hq
  rw [he,order_principal]
  exact prime_order ha hi F hx hp (he ▸ Branches.germ_antitone x hq.2.1)

theorem has_branch (ha : Hypersurface R A) (hx : x ∈ A) :
    ∃ Q, Branches.Component R x (setGerm R x A) Q := by
  by_contra h
  have hm : 1 ∈ (vanishing R A).atPoint x := by
    rw [← germIdeal_eq,Branches.mem_all (example_2_31_i ha.1) (Branches.analytic_all.mp ha.2.1 x)]
    exact fun Q hQ ↦ (h ⟨Q,(Branches.factors_iff ha).mp hQ⟩).elim
  exact ((vanishing R A).mem_support.mp ((support_vanishing ha.2.1).ge hx))
    ((Ideal.eq_top_iff_one _).mpr hm)

end Along

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
