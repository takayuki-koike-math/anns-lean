module

public import ANNS.ChapterIII.CurveGrowthSingular

/-! # ANNS III.2.71–72. All branches together detect germs, and full pullback forces a single branch -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open ANNS.ChapterIII.ComplexTangent
open Modification Cartier Cartier.Pullback IdentityGluing
open Dimension Reduction LocalCoordinates IsLocalRing
open Atlas.Ramification (FiniteMap)
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {R T S L N : LocRingSpC} {n m d : ℕ} {x : R.space} {y : T.space} {z : S.space}
    {π : T ⟶ R} {q : S ⟶ T} {f : N ⟶ R} {u : N ⟶ T} {v : N ⟶ S}
    {A W E K : Set R.space}

theorem germs_ext (k : IsComplexSpace T) (hr : Reduced T) (hu : FiniteMap u)
    (hs : Function.Surjective u.val.base) {a b : LocalRing T y}
    (e : ∀ p (hp : u.val.base p = y),
      FiniteDimension.stalk u p hp a = FiniteDimension.stalk u p hp b) : a = b := by
  let _ := hr y
  apply sub_eq_zero.mp
  have hz := FiniteDimension.detect u k hu hs (a-b) (fun p => by
    change FiniteDimension.stalk u p.val p.property (a-b) = 0
    rw [map_sub,e p.val p.property,sub_self])
  obtain ⟨n,hn⟩ := hz
  exact (show IsNilpotent (a-b) from ⟨n,hn⟩).eq_zero

/-- Surjectivity on the product of the local rings above a point. -/
def FullAt (q : S ⟶ T) (y : T.space) : Prop :=
  ∀ b : ∀ z : S.space, LocalRing S z, ∃ c : ∀ t : T.space, LocalRing T t,
    ∀ z, q.val.base z = y → Pullback.sharp q z (c (q.val.base z)) = b z

theorem FullAt.surjective (h : FullAt q y) (hz : q.val.base z = y) :
    Function.Surjective (Pullback.sharp q z) := by
  intro t
  obtain ⟨c,hc⟩ := h (Function.update (fun p => (0 : LocalRing S p)) z t)
  exact ⟨_,(hc z hz).trans (Function.update_self _ _ _)⟩

theorem FullAt.single (h : FullAt q y) (hz : q.val.base z = y)
    {p : S.space} (hp : q.val.base p = y) : p = z := by
  by_contra he
  obtain ⟨c,hc⟩ := h (Function.update (fun p => (0 : LocalRing S p)) z 1)
  have hz' := hc z hz
  have hp' := hc p hp
  rw [Function.update_self] at hz'
  rw [Function.update_of_ne he] at hp'
  let _ : IsLocalHom (Pullback.sharp q z) := q.val.prop z
  have hu : IsUnit (c (q.val.base z)) :=
    IsLocalHom.map_nonunit (f := Pullback.sharp q z) _ (by rw [hz']; exact isUnit_one)
  rw [hz,← hp] at hu
  have ha := hu.map (Pullback.sharp q p)
  rw [hp'] at ha
  exact not_isUnit_zero ha

theorem FullAt.bijective (h : FullAt q y) (hz : q.val.base z = y)
    (k : IsComplexSpace T) (hr : Reduced T) (hq : FiniteMap q)
    (hs : Function.Surjective q.val.base) :
    Function.Bijective (Pullback.sharp q z) := by
  refine ⟨?_,h.surjective hz⟩
  intro a b he
  apply germs_ext k hr hq hs
  intro p hp
  obtain rfl := h.single hz (hp.trans hz)
  exact he

theorem not_full (k : IsComplexSpace T) (hr : Reduced T) (hy : y ∈ singular T)
    (hq : FiniteMap q) (hs : Function.Surjective q.val.base)
    (d : BlowsUp (vanishing T {y}) q) : ¬ FullAt q y := by
  intro h
  obtain ⟨z,rfl⟩ := hs y
  apply nonprincipal k hr hy
  let e := RingEquiv.ofBijective _ (h.bijective rfl k hr hq hs)
  obtain ⟨t,_,ht⟩ := (invertible_iff_local.mp d.invertible).germs z
  rw [extended_stalk,point_stalk] at ht
  have hi : (Ideal.map (Pullback.sharp q z)
      (maximalIdeal (LocalRing T (q.val.base z)))).IsPrincipal :=
    (Submodule.isPrincipal_iff _).mpr ⟨t,ht⟩
  have hi' := principal_map e.symm.toRingHom hi
  rw [Ideal.map_map,show e.symm.toRingHom.comp (Pullback.sharp q z) =
    RingHom.id _ from RingHom.ext (fun a => e.symm_apply_apply a),Ideal.map_id] at hi'
  exact hi'

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup
