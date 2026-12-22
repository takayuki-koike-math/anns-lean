module

public import ANNS.ChapterIII.FrechetProjectionContinuous

/-! # ANNS III.2.120. A harmonic representative is unique, including in degree zero -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

set_option maxHeartbeats 1000000
namespace ANNS.ChapterIII.FrechetHodge
open Topology Filter Set Function NonnegativeCohomology DolbeaultQuotient
open scoped InnerProductSpace Classical
set_option maxRecDepth 4096

variable (C : ComplexData) (q : ℕ)

abbrev Z := cycles (delta C.d) q

def harmonicCycle : Harmonic C q →ₗ[ℂ] Z C q :=
  (Harmonic C q).subtype.codRestrict _ fun u ↦ ((is_harmonic C q u.val).mp u.property).1

def harmonicClass : Harmonic C q →ₗ[ℂ] Coho C q :=
  (quotient C.d C.dSq q).toLinearMap.comp (harmonicCycle C q)

theorem quotient_zero_iff (u : Z C q) :
    quotient C.d C.dSq q u = 0 ↔ ∃ v, prev C q v = u.val := by
  rw [show quotient C.d C.dSq q u =
      (Submodule.Quotient.mk u : Coho C q) from rfl,Submodule.Quotient.mk_eq_zero]
  cases q with
  | zero =>
    change u ∈ (⊥ : Submodule ℂ (Z C 0)) ↔ _
    rw [Submodule.mem_bot]
    exact ⟨fun he ↦ ⟨0,by rw [he]; rfl⟩,fun ⟨_,hv⟩ ↦ Subtype.ext hv.symm⟩
  | succ q =>
    exact ⟨fun ⟨v,hv⟩ ↦ ⟨v,congrArg Subtype.val hv⟩,fun ⟨v,hv⟩ ↦ ⟨v,Subtype.ext hv⟩⟩

theorem harmonic_prev (u : Harmonic C q) (v : F C (q-1)) :
    ⟪j C q (prev C q v),j C q u.val⟫_ℂ = 0 := by
  rw [prev_adjoint,((is_harmonic C q _).mp u.property).2,map_zero,inner_zero_right]

theorem harmonic_injective : Injective (harmonicClass C q) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  obtain ⟨v,hv⟩ := (quotient_zero_iff C q (harmonicCycle C q u)).mp hu
  change prev C q v = u.val at hv
  have he := harmonic_prev C q u v
  rw [hv,inner_self_eq_zero] at he
  exact Subtype.ext ((C.stage q).injective (he.trans (map_zero _).symm))

end ANNS.ChapterIII.FrechetHodge
