module

public import ANNS.ChapterIII.MonomialPanelCompute

/-! # ANNS III.2.71–72. A ratio chart on the universal blow-up of a smooth center -/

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

/-- Each original normal coordinate remains in its own slot. The pivot
slot is exceptional, and every other normal slot is a ratio. -/
structure Panel (π : T ⟶ R) (y : T.space) (a : Form R Z x m (n+1)) where
  dom : Opens (H (m+(n+1)))
  map : model dom ⟶ T
  immersion : LocallyRingedSpace.IsOpenImmersion map.val
  p : dom
  here : map.val.base p = y
  down : model dom ⟶ model a.domain
  comm : map ≫ π = down ≫ a.map
  pivot : Fin (n+1)
  fixed : ∀ (q : dom) (k : Fin m),
    (show a.domain from down.val.base q).val (k.castAdd (n+1)) = q.val (k.castAdd (n+1))
  lead : ∀ q : dom, (show a.domain from down.val.base q).val (Fin.natAdd m pivot) =
    q.val (Fin.natAdd m pivot)
  ratio : ∀ (q : dom) (k : Fin (n+1)), k ≠ pivot →
    (show a.domain from down.val.base q).val (Fin.natAdd m k) =
      q.val (Fin.natAdd m pivot) * q.val (Fin.natAdd m k)

attribute [local instance] Panel.immersion

variable (c : Panel π y a)

abbrev Panel.key : Fin (m+(n+1)) := Fin.natAdd m c.pivot

theorem Panel.point (q : c.dom) :
    π.val.base (c.map.val.base q) = a.map.val.base (c.down.val.base q) :=
  map_comp _ _ c.comm q

theorem Panel.exceptional (q : c.dom) :
    π.val.base (c.map.val.base q) ∈ Z ↔ q.val c.key = 0 := by
  rw [c.point,a.equation]
  constructor
  · intro h
    exact (c.lead q).symm.trans (congrFun h c.pivot)
  intro h
  funext k
  change (show a.domain from c.down.val.base q).val (Fin.natAdd m k) = 0
  by_cases e : k = c.pivot
  · rw [e,c.lead]; exact h
  change q.val (Fin.natAdd m c.pivot) = 0 at h
  rw [c.ratio q k e,h,zero_mul]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
