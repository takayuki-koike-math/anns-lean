module

public import ANNS.ChapterIII.MonomialPullPlane

/-! # ANNS III.2.71–72. The chart formulas as equalities of holomorphic sections and germs -/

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

theorem pull_axis (f : model Ω ⟶ model Δ) (j : Fin n)
    (s : Sections (model Ω).space ⊤)
    (h : ∀ q : Ω, (show Δ from f.val.base q).val j =
      (model Ω).germValue q (globalGerm (model Ω) q s)) :
    pull f (coord Δ j) = s := by
  have ha := example_2_3_domain Ω
  apply ReducedFunctions.ext (example_2_31_i ha) (Components.manifold_reduced ha)
  intro z
  exact (base_coord f z.val j).symm.trans (h z.val)

theorem Panel.pull_fixed (k : Fin m) :
    pull c.down (coord a.domain (k.castAdd (n+1))) =
      Coordinates.axis c.dom (k.castAdd (n+1)) :=
  pull_axis _ _ _ fun q => (c.fixed q k).trans
    (coord_value (Ω := c.dom) q (k.castAdd (n+1))).symm

theorem Panel.pull_lead : pull c.down (coord a.domain c.key) = Coordinates.axis c.dom c.key :=
  pull_axis _ _ _ fun q => (c.lead q).trans (coord_value (Ω := c.dom) q c.key).symm

theorem Panel.pull_ratio (k : Fin (n+1)) (hk : k ≠ c.pivot) :
    pull c.down (coord a.domain (Fin.natAdd m k)) =
      Coordinates.axis c.dom (Fin.natAdd m k) * Coordinates.axis c.dom c.key := by
  apply pull_axis
  intro q
  rw [map_mul,map_mul,c.ratio q k hk,mul_comm]
  exact congrArg₂ (· * ·) (coord_value (Ω := c.dom) q (Fin.natAdd m k)).symm
    (coord_value (Ω := c.dom) q c.key).symm

theorem Panel.total (W : Set R.space) :
    extendIdeal c.map (extendIdeal π (vanishing R W)) =
      extendIdeal c.down (vanishing (model a.domain) (a.map.val.base ⁻¹' W)) := by
  rw [← extend_comp,c.comm,extend_comp,IdentityGluing.vanishing_pull]

theorem Panel.total_axis {j : Fin (m+(n+1))}
    (hw : ∀ v : a.domain, a.map.val.base v ∈ W ↔ v.val j = 0) (q : c.dom) :
    (extendIdeal c.map (extendIdeal π (vanishing R W))).atPoint q =
      Ideal.span {globalGerm (model c.dom) q (pull c.down (coord a.domain j))} := by
  have he : a.map.val.base ⁻¹' W = plane a.domain j := Set.ext hw
  rw [c.total,he,extended_stalk,plane_ideal,Ideal.map_span,image_singleton]
  exact congrArg (fun z => Ideal.span {z}) (local_global c.down q (coord a.domain j))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
