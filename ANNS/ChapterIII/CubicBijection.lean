module

public import ANNS.ChapterIII.CubicInverse

/-! # ANNS III.2.47. The two inverse identities, also at infinity -/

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

open ANNS.Projective Atlas ProjectiveAtlas
open scoped LinearAlgebra.Projectivization

namespace NodalCubic

theorem inverse_nu {p : P 1} (hp : nu p ≠ node) : inverse (nu p) = p := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [nu_mk] at hp ⊢
    rw [inverse_mk _ (swap_ne _ hp)]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    exact ⟨v 0 ^ 2 - v 1 ^ 2,by funext i; fin_cases i <;> simp [swapXY,homogeneous] <;> ring⟩

theorem nu_inverse {p : P 2} (h : p ∈ curve) (hp : p ≠ node) : nu (inverse p) = p := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [inverse_mk _ (swap_ne _ hp),nu_mk]
    have H : v 1 ^ 2 * v 2 = v 0 ^ 2 * (v 0 + v 2) :=
      sub_eq_zero.mp ((mem_mk hv).mp h)
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨v 1 ^ 2 - v 0 ^ 2,?_⟩
    funext i
    fin_cases i <;> simp [swapXY,homogeneous,mul_comm]
    linear_combination H

theorem injOff : InjOn nu (nu ⁻¹' {node}ᶜ) := by
  intro p hp q hq he
  exact (inverse_nu hp).symm.trans ((congrArg inverse he).trans (inverse_nu hq))

theorem off_node {p : P 2} (h : p ∈ curve) (hp : p ≠ node) : ∃! q, nu q = p :=
  ⟨inverse p,nu_inverse h hp,fun q he ↦ by
    rw [← he] at hp ⊢
    exact (inverse_nu hp).symm⟩

end NodalCubic

end ANNS.ChapterIII.ComplexGeometry
