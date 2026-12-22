module

public import ANNS.ChapterIII.MarkedSimpleDivisor

/-! # ANNS III.2.71–72. The maximal-order transform acquires no exceptional factor -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat
variable {p : Ω}

open Monomial Adapted
attribute [local instance] Form.immersion Panel.immersion
variable {a : Form R Z x m (n+1)}
variable {A B : FiniteIdeal R} (h : IsComplexManifold R) (b : Stage π Z)

include h b

theorem panel_reflect (c : Panel π y a) (hy : π.val.base y ∈ Z)
    (e : (A.pull π).atPoint y ≤ (exceptional π Z).atPoint y ^ (d+1)) :
    π.val.base y ∈ locus A.ideal (d+1) := by
  rw [locus_eq h A.finite]
  have ht : (extendIdeal c.map (extendIdeal π A.ideal)).atPoint c.p ≤
      (extendIdeal c.map (exceptional π Z)).atPoint c.p ^ (1+d) := by
    rw [extended_stalk,extended_stalk c.map,← Ideal.map_pow,Nat.add_comm 1 d]
    apply Ideal.map_mono
    rw [c.here]
    exact e
  rw [← extend_comp,c.comm,extend_comp,extended_stalk c.down] at ht
  have hd : (extendIdeal c.map (extendIdeal π (derivativeIdeal A.ideal d))).atPoint c.p ≤
      (extendIdeal c.map (exceptional π Z)).atPoint c.p := by
    rw [← extend_comp,c.comm,extend_comp,← derivative_open h A.finite,extended_stalk,
      derivative_stalk (example_2_3_domain a.domain) (extend_finite a.map A.finite)]
    have r := panel_compare c h b c.p (D := (extendIdeal a.map A.ideal).atPoint (c.down.val.base c.p)) (P := ⊤) (k := 1) (d := d)
      (by rw [Ideal.mul_top]; exact ht)
    rw [pow_one] at r
    exact r.trans Ideal.mul_le_left
  have hu : c.p ∈ (extendIdeal c.map (exceptional π Z)).support := by
    rwa [extend_support,exceptional_support b,mem_preimage,c.here]
  have hr : c.p ∈ (extendIdeal c.map (extendIdeal π (derivativeIdeal A.ideal d))).support :=
    fun g => hu (top_unique (g.ge.trans hd))
  rwa [extend_support,extend_support,mem_preimage,c.here] at hr

theorem reflects_power (hy : π.val.base y ∈ Z)
    (e : (A.pull π).atPoint y ≤ (exceptional π Z).atPoint y ^ (d+1)) :
    π.val.base y ∈ locus A.ideal (d+1) := by
  obtain ⟨m,n,⟨a⟩⟩ := Adapted.form h b.smooth b.over.downstairs hy
  obtain ⟨c⟩ := panel_at a (RegularCenter.universal b) (y := y) rfl
  exact panel_reflect h b c hy e

theorem no_exceptional (w : MaximalOrder A.ideal d) (e : AlongCenter A.ideal Z d)
    (hy : π.val.base y ∈ Z) :
    ¬ (A.up b e).atPoint y ≤ (exceptional π Z).atPoint y := by
  intro f
  apply w _
  apply reflects_power h b hy
  rw [FiniteIdeal.total b e,pow_succ]
  exact mul_le_mul' le_rfl f

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
