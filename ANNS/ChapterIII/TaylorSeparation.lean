module

public import ANNS.ChapterIII.FiniteTaylor

/-! # ANNS III.2.34. Appendix p.900. Equality modulo every power, then Krull separation -/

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

namespace FiniteTaylor

open MvPolynomial

variable {B D : Type} [CommRing B] [CommRing D] {σ : Type} [Fintype σ]
    {I : Ideal B} {c : ℂ →+* B} {z : σ → B}

variable [IsLocalRing B] [IsLocalRing D] (φ ψ : B →+* D)

omit [Fintype σ] [IsLocalRing B] [IsLocalRing D] in
theorem polynomial_agreement (hc : ∀ a, φ (c a) = ψ (c a)) (hz : ∀ i, φ (z i) = ψ (z i))
    (P : MvPolynomial σ ℂ) : φ (eval₂Hom c z P) = ψ (eval₂Hom c z P) := by
  have e : φ.comp (eval₂Hom c z) = ψ.comp (eval₂Hom c z) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,RingHom.comp_apply,eval₂Hom_C,hc]
    intro i
    rw [RingHom.comp_apply,RingHom.comp_apply,eval₂Hom_X',hz]
  exact RingHom.congr_fun e P

open IsLocalRing

variable [IsLocalHom φ] [IsLocalHom ψ]

theorem local_pow {f : B} {k : ℕ} (hf : f ∈ maximalIdeal B ^ k) :
    φ f ∈ maximalIdeal D ^ k := by
  rw [← maximalIdeal_comap φ] at hf
  exact Ideal.le_comap_pow φ k hf

theorem all_orders (h : Parameters (maximalIdeal B) c z)
    (hc : ∀ a, φ (c a) = ψ (c a)) (hz : ∀ i, φ (z i) = ψ (z i)) (f : B) (k : ℕ) :
    φ f - ψ f ∈ maximalIdeal D ^ k := by
  obtain ⟨P,_,hP⟩ := h.approx k f
  have hf := Ideal.pow_le_pow_right (I := maximalIdeal B) (Nat.le_succ k) hP
  have e := (maximalIdeal D ^ k).sub_mem (local_pow φ hf) (local_pow ψ hf)
  rwa [map_sub,map_sub,polynomial_agreement φ ψ hc hz,sub_sub_sub_cancel_right] at e

theorem hom_ext [IsNoetherianRing D] (h : Parameters (maximalIdeal B) c z)
    (hc : ∀ a, φ (c a) = ψ (c a)) (hz : ∀ i, φ (z i) = ψ (z i)) : φ = ψ := by
  apply RingHom.ext
  intro f
  apply sub_eq_zero.mp
  change φ f - ψ f ∈ (⊥ : Submodule D D)
  rw [← ANNS.ChapterI.theorem_5_15_local (maximalIdeal D)
    (IsLocalRing.maximalIdeal.isMaximal D).ne_top]
  rw [Submodule.mem_iInf]
  intro k
  simpa only [smul_eq_mul,mul_one] using
    (Submodule.smul_mem_smul (all_orders φ ψ h hc hz f k) (Submodule.mem_top (x := (1:D))))

end FiniteTaylor

end ANNS.ChapterIII.ComplexGeometry
