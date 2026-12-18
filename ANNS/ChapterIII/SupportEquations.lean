module

public import ANNS.ChapterIII.IdealMembership
public import ANNS.ChapterIII.DefiningEquations

/-! # ANNS III.2.28. Recovering the support from any finite set of local generators -/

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

namespace DefiningIdeal

variable (J : DefiningIdeal R)

theorem proper_le (hx : x ∈ J.support) :
    J.atPoint x ≤ IsLocalRing.maximalIdeal (LocalRing R x) :=
  IsLocalRing.le_maximalIdeal hx

theorem mem_support_iff :
    x ∈ J.support ↔ ∀ (U : Opens R.space) (hx : x ∈ U) (s : Sections R.space U),
      s ∈ J.onOpen U → R.value ⟨x,hx⟩ s = 0 := by
  constructor
  · intro hp V hv _ hs
    exact (R.value_eq_zero ⟨x,hv⟩ _).mpr (J.proper_le hp (J.germ_mem hv hs))
  intro h he
  obtain ⟨U,hx,s,hs,eq⟩ := (J.mem_atPoint 1).mp ((Ideal.eq_top_iff_one _).mp he)
  have hz : R.germValue x (R.space.presheaf.germ U x hx s) = 0 := h U hx s hs
  rw [eq,map_one] at hz
  exact one_ne_zero hz

theorem atPoint_span (s : Fin n → Sec J.asModule U) (hs : Spans J.asModule s)
    (hx : x ∈ U) :
    J.atPoint x = Ideal.span (Set.range fun i ↦ R.space.presheaf.germ U x hx (s i).val) := by
  apply le_antisymm
  · intro a ha
    change (forgetStalk R x) a ∈ LinearMap.range (J.inclusion x) at ha
    obtain ⟨w,hw⟩ := ha
    obtain ⟨c,hc⟩ := (spans_iff s).mp hs x hx w
    have ht : ∑ i, (forgetStalk R x).symm (c i) * R.space.presheaf.germ U x hx (s i).val = a := by
      apply (forgetStalk R x).injective
      rw [← hw,← hc,map_sum,map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul,RingEquiv.apply_symm_apply,map_smul,J.inclusion_germ,forgetStalk_germ]
      rfl
    rw [← ht]
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i,rfl⟩)
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact J.germ_mem hx (s i).property

theorem support_eqns (s : Fin n → Sec J.asModule U) (hs : Spans J.asModule s)
    (p : U) : p.val ∈ J.support ↔ ∀ i, R.value p (s i).val = 0 := by
  refine ⟨fun h i ↦ J.mem_support_iff.mp h _ p.property _ (s i).property,fun h ↦ ?_⟩
  have he : J.atPoint p.val ≤ IsLocalRing.maximalIdeal (LocalRing R p.val) := by
    rw [J.atPoint_span s hs p.property,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact (R.value_eq_zero p _).mp (h i)
  exact ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top he

end DefiningIdeal

end ANNS.ChapterIII.ComplexGeometry
