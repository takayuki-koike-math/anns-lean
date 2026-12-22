module

public import ANNS.ChapterIII.BlowupAdaptedSimple
public import ANNS.ChapterIII.StrictFiberCodimension

/-! # ANNS III.2.71–72. The atlas blow-up of a point is universal in all complex spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1930000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter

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
variable {Ω : Opens (H m)} {D : Opens (H (n+1))} {p : D}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}

theorem point_lift {x : R.space} (a : Over π {x}) (i : L ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] {q : L.space} (hx : i.val.base q = x)
    (B : IdentityGluing.Square i ρ π)
    (d : BlowsUp (vanishing L {q}) ρ) : BlowsUp (vanishing R {x}) π := by
  have he : i.val.base ⁻¹' ({x} : Set R.space) = {q} := by
    ext z
    change i.val.base z = x ↔ z = q
    rw [← hx]
    exact (embedding i).injective.eq_iff
  apply B.blowsUp
  · rw [support_vanishing a.analytic]
    exact a
  · rw [support_vanishing a.analytic,singleton_subset_iff]
    exact ⟨q,hx⟩
  rw [IdentityGluing.vanishing_pull,he]
  exact d

theorem chart_universal {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] {M : Atlas X} {p : X} (c : Center M p n) :
    BlowsUp (vanishing M.object {p}) c.morphism := by
  let F : Chart X := ⟨n+1,c.e⟩
  let q : target F := ⟨_,c.e.map_source c.mem⟩
  let i := morphism (param_regular c.admitted)
  let _ := param_open c.admitted
  have he : i.val.base q = p := c.e.left_inv c.mem
  obtain ⟨B⟩ := square_charts i (Coordinates.centered q) c he
  exact point_lift (point_over c) i he B (Coordinates.point_universal q)

theorem blowdown_universal (h : IsComplexManifold R) (hp : h.chart.dimension x = n+1) :
    BlowsUp (vanishing R {x}) (blowdown h hp) := by
  let _ := h.hausdorff
  let _ := h.countable
  let c := PointBlowup.origin h hp
  let e := h.chart.identification
  let _ := iso_open e
  let B : IdentityGluing.Square e.hom c.morphism (blowdown h hp) :=
    ⟨𝟙 _,iso_open (Iso.refl _),Category.id_comp _,by
      ext y
      exact ⟨fun _ => ⟨c.morphism.val.base y,rfl⟩,fun _ => ⟨y,rfl⟩⟩⟩
  exact point_lift (blowdown_over h hp) e.hom (q := x) rfl B (chart_universal c)

theorem universal (a : Stage π Z) : BlowsUp (vanishing R Z) π := by
  cases a with
  | point h hp => exact blowdown_universal h hp
  | chart c => exact chart_universal c
  | universal _ _ b => exact b

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter
