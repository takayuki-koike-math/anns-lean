module

public import ANNS.ChapterI.EllipticResolvent
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-! # Spectral alternative for a compactly embedded operator domain

Factor the shifted operator through a compact perturbation of the identity.
The inverse supplied by the Fredholm alternative is bounded into the
strong domain norm. No choice of orthonormal eigenbasis is required.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology
open scoped ComplexOrder

namespace ANNS.BanachPencil

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (T : V ≃L[ℂ] H) (j : V →L[ℂ] H)

/-- The spectrum of the realization with domain inclusion j. -/
def domainSpectrum : Set ℂ :=
  {z | ¬ ∃ R : H →L[ℂ] V, (∀ y, T (R y) - z • j (R y) = y) ∧
    ∀ v, R (T v - z • j v) = v}

theorem domainSpectrum_iff (hc : IsCompactOperator j) (z : ℂ) :
    z ∈ domainSpectrum T j ↔ ∃ v : V, v ≠ 0 ∧ T v = z • j v := by
  constructor
  · intro h
    let G : H →L[ℂ] H := z • (j.comp T.symm.toContinuousLinearMap)
    have hg : IsCompactOperator G := (hc.comp_clm T.symm.toContinuousLinearMap).smul z
    rcases hg.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1 : ℂ) ≠ 0) with h₁|h₂
    · obtain ⟨x,hx⟩ := h₁.exists_hasEigenvector
      have he : G x = x := hx.apply_eq_smul.trans (one_smul ℂ x)
      exact ⟨T.symm x,by
        intro h₀
        apply hx.2
        rw [← T.apply_symm_apply x,h₀,map_zero],by rw [T.apply_symm_apply]; exact he.symm⟩
    · rw [spectrum.mem_resolventSet_iff,map_one,ContinuousLinearMap.isUnit_iff_bijective] at h₂
      let e := ContinuousLinearEquiv.ofBijective (1-G)
        (LinearMap.ker_eq_bot.mpr h₂.1) (LinearMap.range_eq_top.mpr h₂.2)
      have he (v : V) : e (T v) = T v - z • j v := by
        change T v - z • j (T.symm (T v)) = _
        rw [T.symm_apply_apply]
      exfalso
      apply h
      refine ⟨T.symm.toContinuousLinearMap.comp e.symm.toContinuousLinearMap,?_,?_⟩
      · intro y
        change T (T.symm (e.symm y)) - z • j (T.symm (e.symm y)) = _
        rw [← he,T.apply_symm_apply,e.apply_symm_apply]
      · intro v
        change T.symm (e.symm (T v - z • j v)) = _
        rw [← he,e.symm_apply_apply,T.symm_apply_apply]
  · rintro ⟨v,hv,he⟩ ⟨R,_,hR⟩
    apply hv
    have h := hR v
    rw [he,sub_self,map_zero] at h
    exact h.symm

end ANNS.BanachPencil
