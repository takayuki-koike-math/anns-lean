module

public import ANNS.ChapterIII.MonomialPanelExistence

/-! # ANNS III.2.71–72. The strict transform of a coordinate plane, using the actual closure -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2030000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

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
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

variable {R' : LocRingSpC} {p : Ω} {a : Form R Z x m (n+1)}

attribute [local instance] Panel.immersion
variable {W : Set R.space} (c : Panel π y a)

theorem Panel.off (q : c.dom) (hq : q.val c.key ≠ 0) (j : Fin (m+(n+1))) :
    (show a.domain from c.down.val.base q).val j = 0 ↔ q.val j = 0 := by
  refine Fin.addCases ?_ ?_ j
  · intro i
    rw [c.fixed]
  intro i
  by_cases h : i = c.pivot
  · rw [h,c.lead]
  rw [c.ratio _ _ h,mul_eq_zero]
  exact or_iff_right hq

theorem Panel.pre_strict {j : Fin (m+(n+1))}
    (hw : ∀ v : a.domain, a.map.val.base v ∈ W ↔ v.val j = 0) :
    c.map.val.base ⁻¹' strict π Z W =
      closure (plane c.dom j \ plane c.dom c.key) := by
  have ho : IsOpenMap c.map.val.base := c.immersion.base_open.isOpenMap
  rw [strict,ho.preimage_closure_eq_closure_preimage
    c.map.val.base.hom.continuous]
  congr 1
  ext q
  change (π.val.base (c.map.val.base q) ∈ W ∧ π.val.base (c.map.val.base q) ∉ Z) ↔
    (show c.dom from q).val j = 0 ∧ (show c.dom from q).val c.key ≠ 0
  rw [c.exceptional,c.point,hw]
  exact and_congr_left fun h => c.off q h j

theorem Panel.strict_iff {j : Fin (m+(n+1))}
    (hw : ∀ v : a.domain, a.map.val.base v ∈ W ↔ v.val j = 0) (q : c.dom) :
    c.map.val.base q ∈ strict π Z W ↔ j ≠ c.key ∧ q.val j = 0 := by
  change q ∈ c.map.val.base ⁻¹' strict π Z W ↔ _
  rw [c.pre_strict hw]
  by_cases h : j = c.key
  · rw [h,sdiff_self,closure_empty]
    simp
  rw [plane_closure _ h]
  exact (and_iff_right h).symm

theorem Panel.inverse :
    c.map.val.base ⁻¹' (π.val.base ⁻¹' Z) = plane c.dom c.key :=
  Set.ext fun q => c.exceptional q

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
