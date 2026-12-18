module

public import ANNS.ChapterIII.PointEquation

/-! # ANNS III.2.27. Identical zero sets with different defining ideals, already at the stalk -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}
variable {U V W : Opens X} {S T : Set X}

namespace DoublePoint

variable {D E : Opens ℂ}

abbrev coordGerm : LocalRing line.object (0:ℂ) :=
  line.object.space.presheaf.germ ⊤ (0:ℂ) trivial (variableZ ⊤)

theorem germ_Z (h : 0 ∈ D) : line.object.space.presheaf.germ D (0:ℂ) h (variableZ D) = coordGerm :=
  line.object.space.presheaf.germ_res_apply (homOfLE (le_top : D ≤ ⊤)) (0:ℂ) h (variableZ ⊤)

theorem germ_ne : coordGerm ≠ 0 := by
  intro he
  let F := line.object.space.presheaf
  have e : F.germ ⊤ (0:ℂ) trivial (variableZ ⊤) = F.germ ⊤ (0:ℂ) trivial 0 :=
    he.trans (map_zero (F.germ ⊤ (0:ℂ) trivial).hom).symm
  obtain ⟨W,hw,i,j,eq⟩ := F.germ_eq (0:ℂ) trivial trivial _ _ e
  have hh : ∀ᶠ z : ℂ in 𝓝[≠] 0, z = 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (W.isOpen.mem_nhds hw)] with z hz
    exact congrArg (fun s : line.Ring W ↦ s.val ⟨z,hz⟩) eq
  obtain ⟨z,hz,h⟩ := (hh.and self_mem_nhdsWithin).exists
  exact h hz

theorem germ_ideal : line.idealStalk {0} 0 = Ideal.span {coordGerm} := by
  apply le_antisymm
  · intro a ha
    obtain ⟨U,h,s,hs,rfl⟩ := (mem_idealStalk a).mp ha
    obtain ⟨t,rfl⟩ := quotient_exists s hs
    apply Ideal.mem_span_singleton.mpr
    exact ⟨_,(map_mul (line.object.space.presheaf.germ U (0:ℂ) h).hom (variableZ U) t).trans
      (congrArg (· * line.object.space.presheaf.germ U (0:ℂ) h t) (germ_Z h))⟩
  apply Ideal.span_le.mpr
  rintro _ (rfl : _ = coordGerm)
  exact (mem_idealStalk coordGerm).mpr ⟨⊤,trivial,variableZ ⊤,variableZ_mem _,rfl⟩

theorem germ_not_unit : ¬ IsUnit coordGerm := by
  have hz : coordGerm ∈ IsLocalRing.maximalIdeal (LocalRing line.object (0:ℂ)) := by
    rw [← pointIdeal_stalk,germ_ideal]
    exact Ideal.subset_span (mem_singleton _)
  exact hz

theorem strict : Ideal.span ({coordGerm^2} : Set (LocalRing line.object (0:ℂ))) < line.idealStalk {0} 0 := by
  let := (line.modeled.patches (0:ℂ)).domain
  rw [germ_ideal]
  refine lt_of_le_not_ge (Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self _ (by decide))) ?_
  intro h
  obtain ⟨t,ht⟩ := Ideal.span_singleton_le_span_singleton.mp h
  have he : 1 = coordGerm*t := mul_left_cancel₀ germ_ne (by
    rw [mul_one,← mul_assoc,← pow_two,← ht])
  exact germ_not_unit (isUnit_iff_exists_inv.mpr ⟨t,he.symm⟩)

end DoublePoint

end Atlas

end ANNS.ChapterIII.ComplexGeometry
