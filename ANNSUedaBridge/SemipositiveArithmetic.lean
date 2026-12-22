module

public import ANNSUedaBridge.SemipositiveCurve

/-! # ANNS V.2.1. Finite type versus flatness, semipositivity and minimal singularities. -/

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
namespace Curve
variable (hs : Smooth Z) (hc : IsCompact Z) (hk : IsConnected Z) (ha : A.Order 1)
    (h : Criterion hs hc ha)
include hk ha h

theorem finite_iff_infinite :
    (divisor hs hc A).HasFinite ↔ InfiniteType Z :=
  ⟨infinite_of_finite_weights hs hc hk ha,
    fun hi => (flat_of_infinite hs hc hk ha h hi).smooth.finite⟩

theorem smooth_iff_infinite :
    (divisor hs hc A).HasSmooth ↔ InfiniteType Z :=
  ⟨fun hw => infinite_of_finite_weights hs hc hk ha hw.finite,
    fun hi => (flat_of_infinite hs hc hk ha h hi).smooth⟩

theorem flat_iff_infinite :
    (divisor hs hc A).HasFlat ↔ InfiniteType Z :=
  ⟨fun hw => infinite_of_finite_weights hs hc hk ha hw.smooth.finite,
    flat_of_infinite hs hc hk ha h⟩

/-- IV.8.13 supplies flatness on a neighborhood. V.2.1 extends a
semipositive metric to the original surface. -/
theorem semipositive_iff :
    (divisor hs hc A).Semipositive hc.isClosed ↔ InfiniteType Z :=
  (Divisor.global_iff hc).trans (smooth_iff_infinite hs hc hk ha h)

theorem minimal_iff :
    (divisor hs hc A).MinimalNear ↔ ∃ m, FiniteType Z m := by
  constructor
  · intro hm
    exact (finite_iff ⟨J,Ω,A,ha⟩).mpr
      fun hi => hm.not_finite ((finite_iff_infinite hs hc hk ha h).mpr hi)
  rintro ⟨_,hm⟩
  exact finite_type_minimal hs hc hk hm A

theorem semipositive_iff_linearizes :
    (divisor hs hc A).Semipositive hc.isClosed ↔ A.Linearizes :=
  (semipositive_iff hs hc hk ha h).trans (theorem_8_13_iff hs hc hk ha h).1

theorem semipositive_iff_foliates :
    (divisor hs hc A).Semipositive hc.isClosed ↔ A.Foliates :=
  (semipositive_iff hs hc hk ha h).trans (theorem_8_13_iff hs hc hk ha h).2

omit h in
theorem torsion_semipositive_iff (ht : Torsion hs hc) :
    (divisor hs hc A).Semipositive hc.isClosed ↔ InfiniteType Z :=
  semipositive_iff hs hc hk ha (torsion_criterion hs hc hk ha ht)

end Curve

end
end ANNS.ChapterV.DiscWeights
