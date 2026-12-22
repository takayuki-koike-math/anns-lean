module

public import ANNSUedaBridge.SchroederIdeal
public import ANNSUedaBridge.FormalLineCompatible

/-! # ANNS IV.7.3. The ratios wᵢ/Hₙ(wᵢ) are compatible units, with constant term one. -/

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


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
open ANNS.ChapterIII.SmallCycles SmoothCurve
namespace Data
variable (S : Data) (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ)
variable {n m : ℕ} {a b : ℂ} {x : S.Surface}

def coeff (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ) (a : ℂ) (n : ℕ) :
    Line.Family S.center (S.comparison.patches S.center a) :=
  let B := S.stage hu ha n
  let h := Cartier.global_ratio S.cover B.toCover a a S.thin
  Line.family _ _ ((S.chart a).open_source.inter (B.isOpen a))
    h.choose h.choose_spec.1 h.choose_spec.2.1
    (fun p => ⟨p.property,S.stage_domain hu ha n p.val.property p.property⟩)

def coeffAt (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ) (n : ℕ) (hx : x ∈ S.center)
    (hi : x ∈ (S.chart a).source) : Stalk x :=
  ((S.coeff hu ha a n).value ⟨⟨x,hx⟩,hi⟩).val

theorem coeff_eq (n : ℕ) (hx : x ∈ S.center) (hi : x ∈ (S.chart a).source) :
    S.coeffAt hu ha n hx hi * S.inputAt hu ha n hx hi = SmoothCurve.germ S.cover a x hi := by
  let B := S.stage hu ha n
  let h := Cartier.global_ratio S.cover B.toCover a a S.thin
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  change ∀ᶠ y in 𝓝ˢ ({x} : Set S.Surface),
    h.choose y * B.coord a y = S.cover.coord a y
  rw [nhdsSet_singleton]
  filter_upwards [((S.chart a).open_source.inter (B.isOpen a)).mem_nhds
    ⟨hi,S.stage_domain hu ha n hx hi⟩] with y hy
  exact (h.choose_spec.2.2 y hy).symm

theorem coeff_zero (hx : x ∈ S.center) (hi : x ∈ (S.chart a).source) :
    S.coeffAt hu ha 0 hx hi = 1 := by
  apply cancel_germ S.thin S.cover a x hi
  have h := S.coeff_eq hu ha 0 hx hi
  rw [S.inputAt_zero] at h
  exact h.trans (one_mul _).symm

theorem coeff_compatible (a : ℂ) : Line.Compatible (S.coeff hu ha a) := by
  intro m n hmn p
  obtain ⟨⟨x,hx⟩,hi⟩ := p
  change x ∈ (S.chart a).source at hi
  change S.coeffAt hu ha n hx hi - S.coeffAt hu ha m hx hi ∈ ideal S.center x ^ (m+1)
  rw [← S.cancel_input hu ha n hx hi _ (m+1)]
  have he : (S.coeffAt hu ha n hx hi - S.coeffAt hu ha m hx hi) * S.inputAt hu ha n hx hi =
      - (S.coeffAt hu ha m hx hi * (S.inputAt hu ha n hx hi - S.inputAt hu ha m hx hi)) := by
    rw [sub_mul,mul_sub,S.coeff_eq,S.coeff_eq,neg_sub]
  rw [he]
  exact (ideal S.center x ^ (m+2)).neg_mem
    (Ideal.mul_mem_left _ _ (S.compatible_input hu ha hmn hx hi))

end Data

end
end ANNS.ChapterIV.Suspension
