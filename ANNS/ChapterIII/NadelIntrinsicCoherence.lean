module

public import ANNS.ChapterIII.NadelIntrinsicIdeal

/-! # ANNS III.2.134. Nadel coherence for the intrinsic ideal, including varying dimensions -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier


open Atlas ComplexTangent HodgeVolume ChartModel
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {a c : Chart X}
    (ha : A.Admits a) {x : X} {φ ψ : X → EReal} {f : X → ℂ}

open LocalCoordinates AnalyticGeometry QuotientCoherence
variable (h : LocallyEquivalentToPsh A φ)

theorem intrinsic_finite (x : X) : (intrinsic h).FiniteAt x := by
  obtain ⟨a,ha,hx,J,hJ,he⟩ := h.model x
  let i := Atlas.morphism (param_regular ha)
  have hi : LocallyRingedSpace.IsOpenImmersion i.val := param_open ha
  have hm (y : target a) (z : LocalRing A.object (param a y)) :
      localMap i y z ∈ J.atPoint y ↔ z ∈ (intrinsic h).atPoint (param a y) := by
    obtain ⟨U,hy,s,rfl⟩ := A.object.space.presheaf.exists_germ_eq z
    exact (he y U hy s).trans (intrinsic_at_germ h (U := U) hy s).symm
  let y : target a := ⟨a.e x,a.e.map_source hx⟩
  have ht := finite_of_open i J (intrinsic h) hm y (J.finite_iff.mp hJ.1 y)
  change (intrinsic h).FiniteAt (a.e.symm (a.e x)) at ht
  rwa [a.e.left_inv hx] at ht

theorem intrinsic_coherent : (intrinsic h).IsCoherent :=
  A.coherent.sub (intrinsic h).sub.ι ((intrinsic h).finite_iff.mpr (intrinsic_finite h))

/-- III.2.134, first alternative. A global base metric is unnecessary. -/
theorem theorem_2_134 {u : X → WithBot ℝ} (hu : A.PshOn u univ) :
    (intrinsic (LocallyEquivalentToPsh.psh hu)).IsCoherent :=
  intrinsic_coherent _

section
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    {k : ℕ} {b : A.Pure k} (g : Fundamental.Metric b)

theorem intrinsic_eq_ideal (hφ : Admissible (dV g) φ) :
    intrinsic h = ideal A hφ := by
  apply DefiningIdeal.ext_stalk
  intro y
  apply Ideal.ext
  intro z
  obtain ⟨U,hy,s,rfl⟩ := A.object.space.presheaf.exists_germ_eq z
  exact (intrinsic_at_germ h (U := U) hy s).trans ((localMass_volume g).trans
    (at_germ (X := X) (A := A) (U := U) hφ s hy).symm)

theorem intrinsic_eq_pshIdeal {u : X → WithBot ℝ} (hu : A.PshOn u univ) :
    intrinsic (LocallyEquivalentToPsh.psh hu) = pshIdeal (dV g) hu :=
  intrinsic_eq_ideal _ g (psh_admissible _ hu)
end

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
