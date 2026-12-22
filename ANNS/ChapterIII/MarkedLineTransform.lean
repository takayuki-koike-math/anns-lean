module

public import ANNS.ChapterIII.MarkedDerived

/-! # ANNS III.2.71–72. The controlled transform of an invertible ideal is invertible -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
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

variable {A B C H₁ : FiniteIdeal R} {F₁ : FiniteIdeal T}
variable (h : IsComplexManifold R) (b : Stage π Z)

theorem principal_remove {S : Type} [CommRing S] {P Q : Ideal S} {s : S}
    (hs : s ∈ nonZeroDivisors S) (he : P = Ideal.span {s}) (e : (P * Q).IsPrincipal) :
    Q.IsPrincipal := by
  obtain ⟨a,ha⟩ := (Submodule.isPrincipal_iff _).mp e
  change P * Q = Ideal.span {a} at ha
  obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp (show a ∈ Ideal.span {s} by
    rw [← he]
    exact Ideal.mul_le_left (show a ∈ P * Q by rw [ha]; exact Ideal.mem_span_singleton_self _))
  have eq : P * Q = P * Ideal.span {t} := by
    rw [ha,he,Ideal.span_singleton_mul_span_singleton,ht]
  refine ⟨⟨t,?_⟩⟩
  change Q = Ideal.span {t}
  rw [← divide_cancel hs he Q,eq,divide_cancel hs he]

include h b

theorem AlongCenter.invertible (v : Modules.Invertible I.asModule) (a : AlongCenter I Z n) :
    Modules.Invertible (control π Z I n).asModule := by
  have u := (coherent_of_invertible (example_2_31_i h) v).1
  apply invertible_of_principal_stalks (RegularCenter.manifold h b) (a.finite u b)
    (a.dense u b ((nonzero_of_invertible v).dense h u))
  intro y
  obtain ⟨s,hs,he⟩ := ((line_iff.mpr (exceptional_invertible b)).pow n).generator y
  change (exceptional π Z).atPoint y ^ n = _ at he
  apply principal_remove hs he
  rw [← a.factors u b]
  apply principal_extended
  obtain ⟨t,_,ht⟩ := (line_iff.mpr v).generator (π.val.base y)
  exact ⟨⟨t,ht⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
