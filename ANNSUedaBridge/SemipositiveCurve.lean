module

public import ANNSUedaBridge.SemipositiveExtension
public import ANNSUedaBridge.FiniteMetric
public import ANNSUeda.Theorem813
public import ANNSUeda.UedaFrame

/-! # ANNS V.2.1. Global semipositivity and the alternatives in §4.5 for a compact curve. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
open ANNS.ChapterIII ANNS.ChapterIII.Plurisubharmonic
namespace ANNS.ChapterV.DiscWeights
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4600
variable {X : Type} [TopologicalSpace X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
    {Z : Set X} {J : Type} {D : Divisor E Z J}
    {U V W : Set X} {x : X} {u v : X → ℝ} {c : ℝ}
local notation "Iₑ" => 𝓘(ℂ,E)
local notation "Iᵣ" => 𝓘(ℝ,E)
open ANNS.ChapterIV.SmoothCurve
local notation "E₂" => ℂ × ℂ
variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {Ω : Set X} {A : System Z J Ω} {m : ℕ}
    {D₂ : Divisor E₂ Z J}

variable [T2Space X]

omit [T2Space X] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem Divisor.near_iff : D₂.Near ↔ D₂.HasSmooth := by
  constructor
  · rintro ⟨U,φ,ho,hz,h⟩
    exact ⟨U,ho,hz,φ,(weights_iff ho hz).mp h⟩
  rintro ⟨U,ho,hz,φ,h⟩
  exact ⟨U,φ,ho,hz,(weights_iff ho hz).mpr h⟩

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem Divisor.global_iff (hc : IsCompact Z) :
    D₂.Semipositive hc.isClosed ↔ D₂.HasSmooth :=
  (proposition_2_1 _ hc).trans Divisor.near_iff

namespace Curve
variable (hs : Smooth Z) (hc : IsCompact Z) (hk : IsConnected Z) (ha : A.Order 1)

abbrev divisor (A : System Z J Ω) := curveDivisor A (ANNS.ChapterIV.SmoothCurve.empty hs hc)

include hk ha

theorem infinite_of_finite_weights (hw : (divisor hs hc A).HasFinite) :
    InfiniteType Z := by
  by_contra hn
  obtain ⟨_,hf⟩ := (finite_iff ⟨J,Ω,A,ha⟩).mpr hn
  exact (finite_type_minimal hs hc hk hf A).not_finite hw

theorem flat_of_infinite (h : Criterion hs hc ha) (hi : InfiniteType Z) :
    (divisor hs hc A).HasFlat := by
  have hl := (theorem_8_13_iff hs hc hk ha h).1.mp hi
  exact flat_of_frame _ (System.frame_of_linearizes _ hl)

theorem semipositive_of_infinite (h : Criterion hs hc ha) (hi : InfiniteType Z) :
    (divisor hs hc A).Semipositive hc.isClosed :=
  (Divisor.global_iff hc).mpr (flat_of_infinite hs hc hk ha h hi).smooth

end Curve

end
end ANNS.ChapterV.DiscWeights
