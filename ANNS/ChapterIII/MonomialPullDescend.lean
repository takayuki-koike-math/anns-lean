module

public import ANNS.ChapterIII.MonomialPullFactors

/-! # ANNS III.2.71–72. Descent of the product identity through open charts -/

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

theorem descend_product {I J K : DefiningIdeal R} (f : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion f.val]
    (e : ∀ q, (extendIdeal f I).atPoint q =
      (extendIdeal f J).atPoint q * (extendIdeal f K).atPoint q)
    (hx : x ∈ range f.val.base) : I.atPoint x = J.atPoint x * K.atPoint x := by
  obtain ⟨q,rfl⟩ := hx
  have h := e q
  rw [extended_stalk,extended_stalk,extended_stalk,← Ideal.map_mul] at h
  have he := congrArg (Ideal.comap (Pullback.sharp f q)) h
  rwa [Ideal.comap_map_of_bijective (Pullback.sharp f q) (openStalk f q).bijective,
    Ideal.comap_map_of_bijective (Pullback.sharp f q) (openStalk f q).bijective] at he

include c in
theorem Panel.transverse {k : Fin m}
    (hw : ∀ v : a.domain, a.map.val.base v ∈ W ↔ v.val (k.castAdd (n+1)) = 0) :
    (extendIdeal π (vanishing R W)).atPoint y = (vanishing T (strict π Z W)).atPoint y :=
  descend c.map (DefiningIdeal.ext_stalk _ (c.factor_fixed hw)) ⟨c.p,c.here⟩

include c in
theorem Panel.containing {k : Fin (n+1)}
    (hw : ∀ v : a.domain, a.map.val.base v ∈ W ↔ v.val (Fin.natAdd m k) = 0) :
    (extendIdeal π (vanishing R W)).atPoint y =
      (vanishing T (strict π Z W)).atPoint y * (vanishing T (π.val.base ⁻¹' Z)).atPoint y :=
  descend_product c.map (c.factor_tied hw) ⟨c.p,c.here⟩

theorem away_ideal (h : Away π Z) (hw : IsClosed W) (hy : π.val.base y ∉ Z) :
    (extendIdeal π (vanishing R W)).atPoint y = (vanishing T (strict π Z W)).atPoint y := by
  obtain ⟨L,i,hi,he,hj⟩ := h
  apply descend i _ (he.ge hy)
  rw [← extend_comp,IdentityGluing.vanishing_pull,IdentityGluing.vanishing_pull]
  exact congrArg (vanishing L) (Set.ext fun q =>
    (strict_off π hw (show π.val.base (i.val.base q) ∉ Z from he.le ⟨q,rfl⟩)).symm)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
