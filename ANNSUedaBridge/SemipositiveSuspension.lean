module

public import ANNSUedaBridge.SemipositiveArithmetic
public import ANNSUedaBridge.SuspensionMetric

/-! # ANNS V.3.6. The metric on the whole suspension. Cases of (i)–(iii). -/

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


abbrev Semipositive := S.divisor.Semipositive S.compact.isClosed

theorem semipositive_of_tubular (h : S.Tubular) : S.Semipositive :=
  (Divisor.global_iff S.compact).mpr (S.flat_of_tubular h).smooth

theorem semipositive_of_linearizable (h : S.germ.Linearizable) : S.Semipositive :=
  S.semipositive_of_tubular (S.proposition_4_7_2.1.mp h)

theorem not_semipositive_of_finite (h : FiniteType S.center m) : ¬ S.Semipositive :=
  fun hw => (S.minimal_of_finite h).not_finite ((Divisor.global_iff S.compact).mp hw).finite

theorem semipositive_iff_return (hq : 0 < q) (hm : S.μ^q = 1) :
    S.Semipositive ↔ S.returnOrder q = ⊤ :=
  (Divisor.global_iff S.compact).trans (S.smooth_metric_iff hq hm)

theorem semipositive_iff_iterate (hq : 0 < q) (hm : S.μ^q = 1) :
    S.Semipositive ↔ (S.f : ℂ → ℂ)^[q] =ᶠ[𝓝 0] id :=
  (S.semipositive_iff_return hq hm).trans (S.return_top q)

theorem corollary_3_6_periodic_multiplier (hq : 0 < q) (hm : S.μ^q = 1) :
    (S.germ.Linearizable ↔ S.Semipositive) ∧ (S.Semipositive ↔ S.Tubular) := by
  have he := (S.semipositive_iff_return hq hm).trans (S.return_iff_tubular hq hm)
  exact ⟨S.proposition_4_7_2.1.trans he.symm,he⟩

theorem corollary_3_6_hyperbolic (h : ‖S.μ‖ ≠ 1) :
    S.germ.Linearizable ∧ S.Semipositive ∧ S.Tubular := by
  have he := Koenigs.linearizable S.germ h
  exact ⟨he,S.semipositive_of_linearizable he,S.tubular_of_linearizable he⟩

/-- No restriction on the multiplier, provided IV.8.13 applies to the
unitary normal system. -/
theorem corollary_3_6_arithmetic (h : Criterion S.smooth S.compact S.scaled_order) :
    (S.germ.Linearizable ↔ S.Semipositive) ∧ (S.Semipositive ↔ S.Tubular) := by
  have hl : S.Semipositive ↔ S.scaled.Linearizes :=
    Curve.semipositive_iff_linearizes S.smooth S.compact S.connected S.scaled_order h
  have he : S.Semipositive ↔ S.Tubular :=
    hl.trans ((System.ueda_trivial_iff S.smooth S.compact S.scaled_order S.thin).symm.trans
      S.proposition_4_7_2.2.symm)
  exact ⟨S.proposition_4_7_2.1.trans he.symm,he⟩

end Data

end
end ANNS.ChapterIV.Suspension
