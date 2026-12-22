module

public import ANNS.ChapterIII.MarkedNoExceptional

/-! # ANNS III.2.71–72. The weight-one transform agrees with the strict transform defined by closure -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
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

theorem same_linear {D : Type} [CommRing D] [IsLocalRing D] {P Q : Ideal D}
    (h : SurfaceDescent.HasOrder P 1) (v : Q.IsPrincipal) (w : Q ≠ ⊤) (e : P ≤ Q) :
    Q ≤ P := by
  obtain ⟨a,ha⟩ := (Submodule.isPrincipal_iff _).mp v
  change Q = Ideal.span {a} at ha
  have hm : a ∈ maximalIdeal D := le_maximalIdeal w (ha.ge (Ideal.mem_span_singleton_self _))
  rw [ha,Ideal.span_singleton_le_iff_mem]
  by_contra hn
  apply h.sharp
  rw [pow_succ,pow_one]
  intro s hs
  obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp (ha.le (e hs))
  have g : t ∈ maximalIdeal D := by
    intro hu
    obtain ⟨v,hv⟩ := hu.exists_right_inv
    apply hn
    have hr := P.mul_mem_right v hs
    rwa [ht,mul_assoc,hv,mul_one] at hr
  rw [ht]
  exact Ideal.mul_mem_mul hm g

include h b

theorem strict_equation (w : SimpleEquation A) (e : AlongCenter A.ideal Z 1) :
    strict π Z A.ideal.support = (A.up b e).ideal.support := by
  let B := A.up b e
  have g : SimpleEquation B := w.up b h e
  have q : strict π Z A.ideal.support = closure (B.ideal.support \ π.val.base ⁻¹' Z) := by
    rw [strict,preimage_sdiff,e.zero_set A.finite b (by decide)]
    congr 1
    ext z
    exact ⟨fun a => ⟨a.1.resolve_left a.2,a.2⟩,fun a => ⟨Or.inr a.1,a.2⟩⟩
  rw [q]
  refine (closure_minimal sdiff_subset B.ideal.closed).antisymm ?_
  intro y hy
  by_contra hn
  have near : ∀ᶠ z in 𝓝 y, z ∈ B.ideal.support → z ∈ π.val.base ⁻¹' Z := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with z hz hs
    exact Classical.byContradiction fun hx => hz (subset_closure ⟨hs,hx⟩)
  have hz : π.val.base y ∈ Z := near.self_of_nhds hy
  apply no_exceptional h b w.order e hz
  apply same_linear (exceptional_order h b hz) _ (B.ideal.mem_support.mp hy)
  · rw [exceptional_reduced b h,← g.reduced (RegularCenter.manifold h b)]
    exact vanishing_le near
  obtain ⟨a,_,ha⟩ := (line_iff.mpr g.invertible).generator y
  exact ⟨⟨a,ha⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
