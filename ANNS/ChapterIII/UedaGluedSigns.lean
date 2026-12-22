module

public import ANNS.ChapterIII.UedaNeighborhood

/-! # ANNS V.4.6. Normalized positive and negative functions from the glued data -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2630000
set_option synthInstance.maxHeartbeats 220000

open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
open TopologicalSpace ANNS ANNS.ChapterII ComplexGeometry ComplexTangent
open Atlas Filter Set Wirtinger Levi NormalJet NormalJet.Patches
open AnalyticGeometry.Intersection.CurveChange
open scoped Topology Manifold ContDiff ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {J : Type} {m k : ℕ} {B : IsSubmanifold A S} {P : Patches A S J 1}
    {x : X} {z : S} {i : J} {t ε δ : ℝ}

namespace PolarJets

variable (R : PolarJets B P m)

theorem factors (hm : 0 < m) (t ε : ℝ) :
    Factors P (2*(m:ℝ)*t) (perturbed R.s R.χ t ε) := by
  intro z i hi
  let e := adapted P i
  let b := Plane.factor m (R.regularPart i) (R.auxiliary i) t ε
  refine ⟨b ∘ e,?_⟩
  filter_upwards [e.open_source.eventually_mem (admitted hi),
    (e.continuousAt (admitted hi)).eventually ((R.model hi).normalized hm t ε)]
    with x hx he
  obtain ⟨hd,hpos,h0,h1⟩ := he
  refine ⟨hx,?_,hpos,fun h => h0 ((adapted_locus hx).mp h),fun h => ?_⟩
  · change ContDiffAt ℝ ∞ ((b ∘ e) ∘ e.symm) (e x)
    apply hd.congr_of_eventuallyEq
    filter_upwards [e.open_target.eventually_mem (e.map_source hx)] with y hy
    exact congrArg b (e.right_inv hy)
  · have h2 := h1 (mt (adapted_locus hx).mpr h)
    change perturbed R.s R.χ t ε (e.symm (e x)) =
      ‖P.w i x‖ ^ (-(2*(m:ℝ)*t)) * b (e x) at h2
    rwa [e.left_inv hx] at h2

theorem positive (hm : 0 < m) (hd : ∀ z : S, R.works z δ) (ht : 1 < 2*t) :
    Region P (perturbed R.s R.χ t ((2*t-1)*δ)) positiveTest := by
  apply region_of_germs
  intro z
  obtain ⟨i,hi,h⟩ := hd z
  exact ⟨i,hi,((R.model hi).regular hm t ((2*t-1)*δ)).and ((R.model hi).positive hm h ht)⟩

theorem negative (hm : 0 < m) (hd : ∀ z : S, R.works z δ)
    (ht : 0 < t) (hl : 2*t < 1) :
    Region P (perturbed R.s R.χ t ((2*t-1)*δ)) negativeTest := by
  apply region_of_germs
  intro z
  obtain ⟨i,hi,h⟩ := hd z
  exact ⟨i,hi,((R.model hi).regular hm t ((2*t-1)*δ)).and ((R.model hi).negative hm h ht hl)⟩

def family (m : ℕ) (s χ : X → ℝ) (δ a : ℝ) : X → ℝ :=
  let t := a / (2*(m:ℝ))
  perturbed s χ t ((2*t-1)*δ)

theorem families [CompactSpace S] (hm : 0 < m) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ a : ℝ, let φ := family m R.s R.χ δ a
             Factors P a φ ∧ ((m:ℝ) < a → Region P φ positiveTest) ∧
               (0 < a → a < (m:ℝ) → Region P φ negativeTest) := by
  obtain ⟨δ,hδ,hd⟩ := R.choose_parameter
  refine ⟨δ,hδ,?_⟩
  intro a
  let t := a / (2*(m:ℝ))
  have h : 0 < (m:ℝ) := by exact_mod_cast hm
  have e : 2*(m:ℝ)*t = a := mul_div_cancel₀ _ (by positivity)
  refine ⟨?_,fun ha => R.positive (t := t) hm hd ?_,fun ha hb => R.negative (t := t) hm hd ?_ ?_⟩
  · have he := R.factors hm t ((2*t-1)*δ)
    rw [e] at he
    exact he
  · apply lt_of_mul_lt_mul_right _ h.le
    nlinarith
  · exact div_pos ha (by positivity)
  · apply lt_of_mul_lt_mul_right _ h.le
    nlinarith

end PolarJets

end ANNS.ChapterIII.UedaLevi
