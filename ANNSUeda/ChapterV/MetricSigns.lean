module

public import ANNSUeda.ChapterV.FlatWeight

/-! # ANNS V.4.4. Distinguishing finite, smooth semipositive and smooth flat metrics. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}

open ANNS.ChapterIV.SmoothCurve
open Ueda
variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]
  {p : Z} {J : Type} {Ω : Set X} {A : System Z J Ω}

open DiscWeights
open ANNS.ChapterIII.Plurisubharmonic
local notation "E" => ℂ × ℂ
variable {D : Divisor E Z J}

namespace DiscWeights.Divisor

/-- Finite weights, positive in the sense of disc tests. -/
def HasFinite (D : Divisor E Z J) : Prop :=
  ∃ (U : Set X) (ho : IsOpen U) (hz : Z ⊆ U) (φ : J → X → ℝ),
    PshMetric (D.restrict ho hz) (fun i => Plane.ofReal (φ i))

/-- Semipositivity in the usual sense of a smooth Hermitian metric. -/
def HasSmooth (D : Divisor E Z J) : Prop :=
  ∃ (U : Set X) (ho : IsOpen U) (hz : Z ⊆ U) (φ : J → X → ℝ),
    PshMetric (D.restrict ho hz) (fun i => Plane.ofReal (φ i)) ∧
    ∀ i,SmoothOn (φ i) (D.patch i ∩ U)

/-- Here all Levi forms of the smooth weights vanish. -/
def HasFlat (D : Divisor E Z J) : Prop :=
  ∃ (U : Set X) (ho : IsOpen U) (hz : Z ⊆ U) (φ : J → X → ℝ),
    PshMetric (D.restrict ho hz) (fun i => Plane.ofReal (φ i)) ∧
    ∀ i,SmoothOn (φ i) (D.patch i ∩ U) ∧ ∀ x ∈ D.patch i ∩ U,∀ v : E,levi (φ i) x v = 0

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem HasSmooth.finite (h : D.HasSmooth) : D.HasFinite := by
  obtain ⟨U,ho,hz,φ,hp,_⟩ := h
  exact ⟨U,ho,hz,φ,hp⟩

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem HasFlat.smooth (h : D.HasFlat) : D.HasSmooth := by
  obtain ⟨U,ho,hz,φ,hp,hf⟩ := h
  exact ⟨U,ho,hz,φ,hp,fun i => (hf i).1⟩

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem MinimalNear.not_finite (h : D.MinimalNear) : ¬ D.HasFinite := by
  rintro ⟨U,ho,hz,φ,hp⟩
  exact (h _ ho hz).2 ⟨φ,hp⟩

end DiscWeights.Divisor

end
end ANNS.ChapterV
