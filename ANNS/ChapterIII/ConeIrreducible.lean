module

public import ANNS.ChapterIII.ConeDivisorGerms
public import ANNS.ChapterIII.ConeAntiInvariant

/-! # ANNS III.2.68. The first coordinate is irreducible in the local ring at the vertex -/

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

namespace QuadraticCone

open Atlas AnalyticGeometry AnalyticGeometry.Dimension AnalyticGeometry.Fractions
open AnalyticGeometry.LocalEquation
open QuotientCoherence (germAt)
open scoped nonZeroDivisors ENat

open AnalyticGeometry.Cartier AnalyticGeometry.Cartier.Pullback AnalyticGeometry.Cartier.Puncture

abbrev B := LocalRing X (π 0)
abbrev C := LocalRing P (0 : H 2)
abbrev ρ : B →+* C := sharp coverMap (0 : H 2)
abbrev x₀ : B := germ (π 0) 0

theorem prime_s : Prime s := PlaneCusp.axis_prime 0

theorem not_associated {a : B} (ha : a ∈ B⁰) : ¬ Associated (ρ a) s := by
  intro he
  have h := Carries.of_positive ha (full (0 : H 2) ha)
  have eq := (same_positive (full (0 : H 2) ha) (param_regular 0 0)).mpr he
  exact obstruction (positive ha) (eq ▸ h)

theorem unit_right {a b : B} (ha : a ∈ B⁰) (he : ρ a * ρ b = s ^ 2)
    (hd : s ∣ ρ a) : IsUnit b := by
  let := ((corollary_2_5 Node.A.manifold).2 (0 : H 2)).2.1
  obtain ⟨c,hc⟩ := hd
  rw [hc,mul_assoc,pow_two] at he
  have hk := mul_left_cancel₀ prime_s.ne_zero he
  rcases prime_s.irreducible.isUnit_or_isUnit hk.symm with hu|hu
  · exact False.elim (not_associated ha (Associated.symm ⟨hu.unit,hc.symm⟩))
  let : IsLocalHom ρ := coverMap.val.prop (0 : H 2)
  exact (isUnit_map_iff ρ b).mp hu

theorem x_nonunit : ¬ IsUnit x₀ := by
  apply (X.germValue_eq_zero (π 0) x₀).mp
  rw [x₀,coordinate_value,vertex_zero]
  rfl

theorem x_irreducible : Irreducible x₀ := by
  refine ⟨x_nonunit,fun a b he ↦ ?_⟩
  have hr : x₀ ∈ B⁰ := regular_germ (π 0) 0
  rw [he,mul_mem_nonZeroDivisors] at hr
  have e : ρ a * ρ b = s ^ 2 := (map_mul ρ a b).symm.trans
    ((congrArg ρ he.symm).trans (x_sq 0))
  rcases prime_s.dvd_or_dvd (show s ∣ ρ a * ρ b from e.symm ▸ dvd_pow_self s (by decide : 2 ≠ 0)) with ha|hb
  · exact Or.inr (unit_right hr.1 e ha)
  exact Or.inl (unit_right hr.2 ((mul_comm _ _).trans e) hb)

end QuadraticCone

end ANNS.ChapterIII.ComplexGeometry
