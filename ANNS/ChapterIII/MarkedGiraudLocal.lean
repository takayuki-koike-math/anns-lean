module

public import ANNS.ChapterIII.MarkedPanelLift

/-! # ANNS III.2.71–72. Descent of the differential estimate through a blowup chart -/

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
open RegularCenter
attribute [local instance] Form.immersion Panel.immersion
variable {a : Form R Z x m (n+1)}
variable {G : DefiningIdeal T}
variable (h : IsComplexManifold R) (b : Stage π Z)
    (u : LocallyFinitelyGenerated I.asModule) (v : LocallyFinitelyGenerated G.asModule)
    (e : Factors (extendIdeal π I) (exceptional π Z) (k+d) G)

theorem le_after_open {D P Q : DefiningIdeal T} (j : L ⟶ T)
    [LocallyRingedSpace.IsOpenImmersion j.val] (z : L.space) (hz : j.val.base z = y)
    (a : (extendIdeal j D).atPoint z ≤
      (extendIdeal j P).atPoint z ^ k * (extendIdeal j Q).atPoint z) :
    D.atPoint y ≤ P.atPoint y ^ k * Q.atPoint y := by
  rw [extended_stalk,extended_stalk,extended_stalk,← Ideal.map_pow,← Ideal.map_mul,
    Ideal.map_le_iff_le_comap,
    Ideal.comap_map_of_bijective (Pullback.sharp j z) (openStalk j z).bijective,hz] at a
  exact a

include h b u v e

theorem on_panel (c : Panel π y a) :
    (extendIdeal π (derivativeIdeal I d)).atPoint y ≤ (exceptional π Z).atPoint y ^ k *
      (derivativeIdeal G d).atPoint y := by
  apply le_after_open c.map c.p c.here
  have u' := extend_finite a.map u
  have v' := extend_finite c.map v
  have l := e.pull c.map c.p
  rw [← extend_comp,c.comm,extend_comp,extended_stalk] at l
  rw [← extend_comp,c.comm,extend_comp,← derivative_open h u,← derivative_open (manifold h b) v,
    extended_stalk,derivative_stalk (example_2_3_domain a.domain) u',
    derivative_stalk (example_2_3_domain c.dom) v']
  exact panel_compare c h b c.p l.le

theorem off_panel (hy : π.val.base y ∉ Z) :
    (extendIdeal π (derivativeIdeal I d)).atPoint y ≤ (exceptional π Z).atPoint y ^ k *
      (derivativeIdeal G d).atPoint y := by
  obtain ⟨L,j,_,he,_⟩ := b.over.away
  obtain ⟨z,hz⟩ := he.ge (show y ∈ π.val.base ⁻¹' Zᶜ from hy)
  have off (q : L.space) : (extendIdeal j (exceptional π Z)).atPoint q = ⊤ := by
    rw [extended_stalk,(exceptional π Z).off_support (by
      rw [exceptional_support b]
      exact he.le ⟨q,rfl⟩),Ideal.map_top]
  have t : extendIdeal (j ≫ π) I = extendIdeal j G := by
    rw [extend_comp]
    apply DefiningIdeal.ext_stalk
    intro q
    rw [e.pull j q,off,← Ideal.one_eq_top,one_pow,one_mul]
  apply le_after_open j z hz
  rw [off,← Ideal.one_eq_top,one_pow,one_mul,← extend_comp,← derivative_open h u,
    ← derivative_open (manifold h b) v,t]

theorem giraud_total (y : T.space) :
    (extendIdeal π (derivativeIdeal I d)).atPoint y ≤ (exceptional π Z).atPoint y ^ k *
      (derivativeIdeal G d).atPoint y := by
  by_cases hy : π.val.base y ∈ Z
  · obtain ⟨m,n,⟨a⟩⟩ := Adapted.form h b.smooth b.over.downstairs hy
    obtain ⟨c⟩ := panel_at a (RegularCenter.universal b) (y := y) rfl
    exact on_panel h b u v e c
  exact off_panel h b u v e hy

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
