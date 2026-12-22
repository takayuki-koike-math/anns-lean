module

public import ANNS.ChapterIII.MonomialPullSection

/-! # ANNS III.2.71–72. Reduced exceptional and old factors on a ratio chart -/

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

open Along
variable {i j : Fin m} {A B : Set R.space}

theorem Panel.factor_exceptional (q : c.dom) :
    (extendIdeal c.map (vanishing T (π.val.base ⁻¹' Z))).atPoint q =
      Ideal.span {variableGerm q c.key} := by
  rw [IdentityGluing.vanishing_pull,c.inverse,plane_ideal]

theorem Panel.factor_old {j : Fin (m+(n+1))}
    (hw : ∀ v : a.domain, a.map.val.base v ∈ W ↔ v.val j = 0)
    (hj : j ≠ c.key) (q : c.dom) :
    (extendIdeal c.map (vanishing T (strict π Z W))).atPoint q =
      Ideal.span {variableGerm q j} := by
  rw [IdentityGluing.vanishing_pull,c.pre_strict hw,plane_closure _ hj,plane_ideal]

theorem Panel.factor_absent
    (hw : ∀ v : a.domain, a.map.val.base v ∈ W ↔ v.val c.key = 0) (q : c.dom) :
    (extendIdeal c.map (vanishing T (strict π Z W))).atPoint q = ⊤ := by
  have he := example_2_31_i (example_2_3_domain c.dom)
  have hz : AnalyticSubset (model c.dom) ∅ := finite_analytic he finite_empty
  rw [IdentityGluing.vanishing_pull,c.pre_strict hw,sdiff_self,closure_empty]
  exact DefiningIdeal.off_support _ (by rw [support_vanishing hz]; exact notMem_empty _)

theorem Panel.factor_fixed {k : Fin m}
    (hw : ∀ v : a.domain, a.map.val.base v ∈ W ↔ v.val (k.castAdd (n+1)) = 0)
    (q : c.dom) :
    (extendIdeal c.map (extendIdeal π (vanishing R W))).atPoint q =
      (extendIdeal c.map (vanishing T (strict π Z W))).atPoint q := by
  rw [c.total_axis hw,c.pull_fixed,c.factor_old hw (separate k c.pivot)]

theorem Panel.factor_tied {k : Fin (n+1)}
    (hw : ∀ v : a.domain, a.map.val.base v ∈ W ↔ v.val (Fin.natAdd m k) = 0)
    (q : c.dom) :
    (extendIdeal c.map (extendIdeal π (vanishing R W))).atPoint q =
      (extendIdeal c.map (vanishing T (strict π Z W))).atPoint q *
        (extendIdeal c.map (vanishing T (π.val.base ⁻¹' Z))).atPoint q := by
  rw [c.factor_exceptional]
  by_cases e : k = c.pivot
  · subst k
    rw [c.factor_absent hw,Ideal.top_mul]
    rw [c.total_axis (j := c.key) hw,c.pull_lead]
  have hn : Fin.natAdd m k ≠ c.key := fun h => e (Fin.natAdd_injective _ _ h)
  rw [c.factor_old hw hn,c.total_axis hw,c.pull_ratio k e,map_mul,Ideal.span_singleton_mul_span_singleton]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
