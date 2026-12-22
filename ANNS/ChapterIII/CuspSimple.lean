module

public import ANNS.ChapterIII.CuspSeparation

/-! # ANNS III.2.73. Smoothness of the four final components and coverage of the support. -/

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

theorem c₃_smooth : ∀ p ∈ C₃.val, SmoothLocus.At A₂.up.object C₃.val p 1 := by
  apply A₂.smooth_lift (P := C₂) c₂_smooth
  intro p hp he
  obtain rfl := (meet_one p).mp ⟨hp,he⟩
  exact A₂.first.smooth_parallel 1 1 (G := C₃.val) (z := ![0,1])
    (fun z ↦ (first_chart z).2.2.1) hp

theorem e₁_smooth : ∀ p ∈ E₁.val, SmoothLocus.At A₂.up.object E₁.val p 1 := by
  apply A₂.smooth_lift (P := E₁₂) e₁₂_smooth
  intro p hp he
  obtain rfl := (meet_infty p).mp ⟨hp,he⟩
  exact A₂.second.smooth_axis 0 (G := E₁.val) (fun z ↦ (second_chart z).2.1) 0 hp

theorem e₂_smooth : ∀ p ∈ E₂.val, SmoothLocus.At A₂.up.object E₂.val p 1 := by
  apply A₂.smooth_lift (P := A₁.exc) (smooth_exceptional A₁.center)
  intro p hp he
  obtain rfl := (meet_zero p).mp ⟨hp,he⟩
  exact A₂.first.smooth_axis 1 (G := E₂.val) (fun z ↦ (first_chart z).2.1) 0 hp

theorem third_support : S₃ = C₃.val ∪ E₁.val ∪ E₂.val ∪ E₃.val := by
  change σ₃.val.base ⁻¹' S₂ = _
  obtain ⟨h₁,h₂⟩ := (first_trace_meet A₂.origin).mpr rfl
  have hc := ((c₂_meet _).mpr rfl).1
  rw [second_support,preimage_union,preimage_union,
    total_set σ₃ (analytic_closed C₂.property.1) (singleton_subset_iff.mpr hc),
    total_set σ₃ (analytic_closed E₁₂.property.1) (singleton_subset_iff.mpr h₁),
    total_set σ₃ (analytic_closed A₁.exc.property.1) (singleton_subset_iff.mpr h₂)]
  change (C₃.val ∪ E₃.val) ∪ (E₁.val ∪ E₃.val) ∪ (E₂.val ∪ E₃.val) = _
  ext p
  simp only [mem_union]
  tauto

theorem normal₃ (p : A₂.center.space) (h : p ∈ S₃) : NormalAt A₂.up.object S₃ p := by
  by_cases he : p ∈ E₃.val
  · rcases A₂.fiber he with ⟨z,rfl⟩|⟨z,rfl⟩
    · apply A₂.first.normal_lines (j := 1) _ ((A₂.first_exc z).mp he)
      intro w
      obtain ⟨hn,h₀,h₁,hr⟩ := first_chart w
      rw [third_support,mem_union,mem_union,mem_union,h₀,h₁,hr]
      tauto
    apply A₂.second.normal_lines (j := 0) _ ((A₂.second_exc z).mp he)
    intro w
    obtain ⟨hn,h₀,h₁,hr⟩ := second_chart w
    rw [third_support,mem_union,mem_union,mem_union,h₀,h₁,hr]
    tauto
  exact normal_away A₂.modification (B := S₂) he (normal₂ h he)

end Cusp

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
