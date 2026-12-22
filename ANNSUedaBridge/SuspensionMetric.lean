module

public import ANNSUedaBridge.FiniteMetric
public import ANNSUedaBridge.ReturnSuspension
public import ANNSUeda.ChapterV.CurveFlatMetric

/-! # ANNS IV.7 and V.4.6. Flat, smooth and finite semipositive weights versus the return map. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterV


open DiscWeights
namespace Data
variable (S : Data) {q m : ℕ}

/-- Divisor bundle of the zero section in the normalized unitary system. -/
abbrev divisor := curveDivisor S.scaled S.thin

theorem flat_of_tubular (h : S.Tubular) : S.divisor.HasFlat :=
  flat_of_frame S.thin (S.proposition_4_7_2.2.mp h)

theorem minimal_of_finite (h : FiniteType S.center m) : S.divisor.MinimalNear :=
  finite_type_minimal S.smooth S.compact S.connected h S.scaled

/-- For torsion multiplier, even finite psh weights force a periodic germ. -/
theorem finite_metric_iff (hq : 0 < q) (hm : S.μ^q = 1) :
    S.divisor.HasFinite ↔ (S.f : ℂ → ℂ)^[q] =ᶠ[𝓝 0] id := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨_,hf,_⟩ := (S.finite_iff_iterate hq hm).mpr hn
    exact (S.minimal_of_finite hf).not_finite h
  intro he
  exact (S.flat_of_tubular ((S.return_iff_tubular hq hm).mp
    ((S.return_top q).mpr he))).smooth.finite

theorem flat_iff_return (hq : 0 < q) (hm : S.μ^q = 1) :
    S.divisor.HasFlat ↔ S.returnOrder q = ⊤ := by
  refine ⟨fun h => (S.return_top _).mpr ((S.finite_metric_iff hq hm).mp h.smooth.finite),?_⟩
  exact fun h => S.flat_of_tubular ((S.return_iff_tubular hq hm).mp h)

/-- The smooth semipositivity question can be read from one iterate. -/
theorem smooth_metric_iff (hq : 0 < q) (hm : S.μ^q = 1) :
    S.divisor.HasSmooth ↔ S.returnOrder q = ⊤ := by
  exact ⟨fun h => (S.return_top _).mpr ((S.finite_metric_iff hq hm).mp h.finite),
    fun h => ((S.flat_iff_return hq hm).mpr h).smooth⟩

theorem minimal_iff_finite (hq : 0 < q) (hm : S.μ^q = 1) :
    S.divisor.MinimalNear ↔ ∃! n, S.UedaAt n := by
  constructor
  · intro h
    have hn : ¬ ((S.f : ℂ → ℂ)^[q] =ᶠ[𝓝 0] id) := fun he =>
      h.not_finite ((S.finite_metric_iff hq hm).mpr he)
    exact (S.ueda_of_iterate hq hm hn).2
  rintro ⟨n,h,_⟩
  exact S.minimal_of_finite h.finite

theorem minimal_iff_return (hq : 0 < q) (hm : S.μ^q = 1) :
    S.divisor.MinimalNear ↔ S.returnOrder q ≠ ⊤ := by
  rw [S.minimal_iff_finite hq hm,S.ueda_iff_nontrivial hq hm,
    ne_eq,S.return_iff_tubular hq hm,S.proposition_4_7_2.2]

end Data

end
end ANNS.ChapterIV.Suspension
