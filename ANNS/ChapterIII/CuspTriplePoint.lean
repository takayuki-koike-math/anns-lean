module

public import ANNS.ChapterIII.CuspTangency

/-! # ANNS III.2.73. The second blow-up has just one triple point. -/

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

theorem first_trace_meet (p : A₁.center.space) :
    p ∈ E₁₂.val ∧ p ∈ A₁.exc.val ↔ p = A₂.origin := by
  constructor
  · rintro ⟨hp,he⟩
    rcases A₁.fiber he with ⟨z,rfl⟩|⟨z,rfl⟩
    · exact ((e₁₂ z).1 hp).elim
    exact congrArg A₂.loc (pair_ext ((e₁₂ z).2.mp hp) ((A₁.second_exc z).mp he))
  rintro rfl
  exact ⟨(e₁₂ 0).2.mpr rfl,(A₁.second_exc 0).mpr rfl⟩

theorem c₂_meet (p : A₁.center.space) :
    p ∈ C₂.val ∧ p ∈ A₁.exc.val ↔ p = A₂.origin := by
  constructor
  · rintro ⟨hp,he⟩
    rcases A₁.fiber he with ⟨z,rfl⟩|⟨z,rfl⟩
    · have e := (c₂_cd z).mp hp
      rw [(A₁.first_exc z).mp he,zero_mul] at e
      exact (zero_ne_one e).elim
    have h := (A₁.second_exc z).mp he
    exact congrArg A₂.loc (pair_ext (((c₂_ab z).mp hp).symm.trans h) h)
  rintro rfl
  exact ⟨(c₂_ab 0).mpr rfl,(A₁.second_exc 0).mpr rfl⟩

theorem old_meet (p : A₁.center.space) :
    p ∈ E₁₂.val ∧ p ∈ C₂.val ↔ p = A₂.origin := by
  constructor
  · rintro ⟨hp,he⟩
    have h := (first_meet _).mp ⟨lift_mem A₁ C₁ he,lift_mem A₁ A₀.exc hp⟩
    exact (first_trace_meet p).mp ⟨hp,h⟩
  rintro rfl
  exact ⟨((first_trace_meet _).mpr rfl).1,((c₂_meet _).mpr rfl).1⟩

theorem c₂_smooth : ∀ p ∈ C₂.val, SmoothLocus.At A₁.up.object C₂.val p 1 := by
  apply A₁.smooth_lift (P := C₁) (fun p hp ↦ (c₁_regular p hp).1)
  intro p hp he
  obtain rfl := (c₂_meet p).mp ⟨hp,he⟩
  exact (A₂.graph_regular (G := C₂.val) (k := 1) (fun z ↦ by rw [pow_one];exact c₂_ab z)
    (z := 0) hp).1

theorem e₁₂_smooth : ∀ p ∈ E₁₂.val, SmoothLocus.At A₁.up.object E₁₂.val p 1 := by
  apply A₁.smooth_lift (P := A₀.exc) (smooth_exceptional A₀.center)
  intro p hp he
  obtain rfl := (first_trace_meet p).mp ⟨hp,he⟩
  exact A₂.smooth_axis 0 (fun z ↦ (e₁₂ z).2) 0 hp

theorem second_support : S₂ = C₂.val ∪ E₁₂.val ∪ A₁.exc.val := by
  change σ₂.val.base ⁻¹' S₁ = _
  obtain ⟨h₁,h₂⟩ := (first_meet A₁.origin).mpr rfl
  rw [first_support,preimage_union,
    total_set σ₂ (analytic_closed C₁.property.1) (singleton_subset_iff.mpr h₁),
    total_set σ₂ (analytic_closed A₀.exc.property.1) (singleton_subset_iff.mpr h₂)]
  change (C₂.val ∪ A₁.exc.val) ∪ (E₁₂.val ∪ A₁.exc.val) = _
  ext p
  simp only [mem_union]
  tauto

theorem normal₂ {q : A₁.center.space} (h : q ∈ S₂) (hn : q ≠ A₂.origin) :
    NormalAt A₁.up.object S₂ q := by
  by_cases he : q ∈ A₁.exc.val
  · have hc : q ∉ C₂.val := fun r ↦ hn ((c₂_meet q).mp ⟨r,he⟩)
    have hf : q ∉ E₁₂.val := fun r ↦ hn ((first_trace_meet q).mp ⟨r,he⟩)
    have ho := ((analytic_closed C₂.property.1).union (analytic_closed E₁₂.property.1)).isOpen_compl
    rw [second_support]
    apply normal_congr _ (A₁.exc_normal he)
    filter_upwards [ho.mem_nhds (show q ∈ (C₂.val ∪ E₁₂.val)ᶜ from not_or.mpr ⟨hc,hf⟩)]
      with p hp
    exact (or_iff_right hp).symm
  exact normal_away A₁.modification (B := S₁) he (normal₁ h he)

end Cusp

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
