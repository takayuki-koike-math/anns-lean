module

public import ANNS.ChapterIII.FrechetHarmonicDual

/-! # ANNS III.2.120. Harmonic representatives of ordinary unreduced cohomology -/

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

theorem harmonic_finite (hf : FiniteCohomology C) :
    FiniteDimensional ℂ (Harmonic C q) := by
  have := hf q
  exact FiniteDimensional.of_injective (harmonicClass C q) (harmonic_injective C q)

theorem harmonic_surjective (h : Regular C) (hf : FiniteCohomology C) :
    Surjective (harmonicClass C q) := by
  apply LinearMap.dualMap_injective_iff.mp
  apply (injective_iff_map_eq_zero _).mpr
  intro L hL
  obtain ⟨u,hu⟩ := dual_harmonic C q h hf L
  have he : L (quotient C.d C.dSq q (harmonicCycle C q u)) = 0 :=
    DFunLike.congr_fun hL u
  rw [hu] at he
  change ⟪j C q u.val,j C q u.val⟫_ℂ = 0 at he
  rw [inner_self_eq_zero] at he
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact (hu v).trans (by rw [he,inner_zero_left];rfl)

def harmonicIso (h : Regular C) (hf : FiniteCohomology C) :
    Harmonic C q ≃ₗ[ℂ] Coho C q :=
  LinearEquiv.ofBijective _ ⟨harmonic_injective C q,harmonic_surjective C q h hf⟩

theorem closed_split (h : Regular C) (hf : FiniteCohomology C)
    (u : F C q) (hu : C.d q u = 0) :
    ∃ v : Harmonic C q, ∃ a, u = v.val + prev C q a := by
  let t : Z C q := ⟨u,hu⟩
  obtain ⟨v,hv⟩ := harmonic_surjective C q h hf (quotient C.d C.dSq q t)
  have he : quotient C.d C.dSq q (t - harmonicCycle C q v) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact hv.symm
  obtain ⟨a,ha⟩ := (quotient_zero_iff C q _).mp he
  change prev C q a = u - v.val at ha
  exact ⟨v,a,by rw [ha,add_sub_cancel]⟩

end ANNS.ChapterIII.FrechetHodge
