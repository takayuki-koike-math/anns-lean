module

public import ANNS.ChapterIII.CuspFinalTraces
public import ANNS.ChapterIII.PanelIncidence

/-! # ANNS III.2.73. Smoothness of the strict cusp and its unique intersection with the first exceptional curve. -/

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

namespace Surface

open LocRingSpC Atlas PointBlowup Modification Resolution

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M : Atlas X} {N : Atlas Y}

namespace Cusp

open PlaneCusp Panel Principal Cartier Cartier.Pullback LocalEquation Fractions Twist
open ANNS.ChapterIII.VanishingOrder
open scoped ENat

attribute [local instance] Center.separated Center.countable

open Crossings

theorem c₁_cover {p : A₀.center.space} (hp : p ∈ C₁.val) : ∃ z, A₁.loc z = p := by
  rcases A₀.charts (q := p) (mem_univ _) with h|⟨w,rfl⟩
  · exact h
  have e := (c₁_st w).mp hp
  apply A₀.recover
  intro hw
  rw [hw,zero_pow (by decide),zero_mul] at e
  exact one_ne_zero e

theorem c₁_regular (p : A₀.center.space) (hp : p ∈ C₁.val) :
    SmoothLocus.At A₀.up.object C₁.val p 1 ∧ NormalAt A₀.up.object C₁.val p := by
  obtain ⟨z,rfl⟩ := c₁_cover hp
  exact A₁.graph_regular c₁_uv hp

theorem smooth_outside (p : H 2) (hp : p ∈ PlaneCusp.curve) (hn : p ≠ 0) :
    SmoothLocus.At plane PlaneCusp.curve p 1 := by
  obtain ⟨q,hq⟩ := A₀.modification.onto p
  have hc := analytic_closed divisorC.property.1
  have he : σ₁.val.base q ∉ ({A₀.origin} : Set plane.space) := fun h ↦ hn (hq.symm.trans h)
  have hu : q ∈ C₁.val := (strict_off σ₁ hc he).mpr (by rw [hq];exact hp)
  have h := (smooth_off A₀.modification he hc).mp (c₁_regular q hu).1
  rwa [hq] at h

theorem first_meet (p : A₀.center.space) :
    p ∈ C₁.val ∧ p ∈ A₀.exc.val ↔ p = A₁.origin := by
  constructor
  · rintro ⟨hp,he⟩
    obtain ⟨z,rfl⟩ := c₁_cover hp
    have e := (A₀.first_exc z).mp he
    have f := (c₁_uv z).mp hp
    rw [e] at f
    exact congrArg A₁.loc (pair_ext e ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp f))
  rintro rfl
  exact ⟨(c₁_uv 0).mpr (zero_pow (by decide)),(A₀.first_exc 0).mpr rfl⟩

abbrev S₁ : Set A₀.up.object.space := σ₁.val.base ⁻¹' divisorC.val
abbrev S₂ : Set A₁.up.object.space := π₂.val.base ⁻¹' divisorC.val
abbrev S₃ : Set A₂.up.object.space := π₃.val.base ⁻¹' divisorC.val

theorem first_support : S₁ = C₁.val ∪ A₀.exc.val :=
  total_set σ₁ (analytic_closed divisorC.property.1)
    (singleton_subset_iff.mpr (show A₀.origin ∈ divisorC.val from
      (show (0 : ℂ)^2 = 0^3 by norm_num)))

theorem normal₁ {q : A₀.center.space} (h : q ∈ S₁) (hn : q ≠ A₁.origin) :
    NormalAt A₀.up.object S₁ q := by
  rw [first_support] at h ⊢
  have he := mt (first_meet q).mp hn
  rcases h with h|h
  · have hv := (analytic_closed A₀.exc.property.1).isOpen_compl.mem_nhds
      (show q ∈ A₀.exc.valᶜ from fun e ↦ he ⟨h,e⟩)
    apply normal_congr _ (c₁_regular q h).2
    filter_upwards [hv] with p hp
    exact (or_iff_left hp).symm
  have hv := (analytic_closed C₁.property.1).isOpen_compl.mem_nhds
    (show q ∈ C₁.valᶜ from fun e ↦ he ⟨e,h⟩)
  apply normal_congr _ (A₀.exc_normal h)
  filter_upwards [hv] with p hp
  exact (or_iff_right hp).symm

end Cusp

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
