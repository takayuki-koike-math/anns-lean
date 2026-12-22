module

public import ANNS.ChapterIII.CurveGrowthBranches

/-! # ANNS III.2.71–72. Intermediate products of germs inside the fixed module and strict growth -/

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

open Oka.Transfer (Fiber)

attribute [local instance] action

/-- Pull back independent germs on the intermediate space along the fixed
dominating map. Only germs at points above x enter this definition. -/
def level (x : R.space) (e : u ≫ π = f) : Bounds f x where
  carrier := {a | ∃ b : ∀ t : T.space, LocalRing T t,
    ∀ p : Fiber (FiniteDimension.base f) x,
      Pullback.sharp u p.val (b (u.val.base p.val)) = a p}
  zero_mem' := ⟨fun _ => 0,fun _ => map_zero _⟩
  add_mem' := by
    rintro a b ⟨s,hs⟩ ⟨t,ht⟩
    exact ⟨fun i => s i + t i,fun p => by rw [map_add,hs,ht]; rfl⟩
  smul_mem' := by
    rintro r a ⟨s,hs⟩
    let b := fun t : T.space =>
      if h : π.val.base t = x then FiniteDimension.stalk π t h r else 0
    refine ⟨fun t => b t * s t,fun p => ?_⟩
    have h : π.val.base (u.val.base p.val) = x := by
      change (u ≫ π).val.base p.val = x
      rw [e]
      exact p.property
    rw [map_mul,hs,show b (u.val.base p.val) = _ from dite_eq_left h,
      scalar e p.val p.property h]
    rfl

theorem level_le (x : R.space) (e : u ≫ π = f) (ev : v ≫ q = u)
    (e' : v ≫ q ≫ π = f) : level x e ≤ level x e' := by
  subst u
  rintro a ⟨b,hb⟩
  refine ⟨fun z => Pullback.sharp q z (b (q.val.base z)),fun p => ?_⟩
  have h := hb p
  rw [sharp_comp] at h
  exact h

theorem full_of_le (e : u ≫ π = f) (ev : v ≫ q = u) (e' : v ≫ q ≫ π = f)
    (k : IsComplexSpace S) (hr : Reduced S) (hv : FiniteMap v)
    (hs : Function.Surjective v.val.base)
    (hy : π.val.base y = x) (hl : level x e' ≤ level x e) : FullAt q y := by
  subst u
  intro b
  let a : Germs f x := fun p =>
    Pullback.sharp v p.val (b (v.val.base p.val))
  obtain ⟨c,hc⟩ := hl (show a ∈ level x e' from ⟨b,fun _ => rfl⟩)
  refine ⟨c,fun z hz => ?_⟩
  apply germs_ext k hr hv hs
  intro p hp
  subst z
  have hf : f.val.base p = x := by
    rw [← e]
    exact (congrArg π.val.base hz).trans hy
  have hi := hc ⟨p,hf⟩
  rw [sharp_comp] at hi
  exact hi

theorem level_lt (e : u ≫ π = f) (ev : v ≫ q = u) (e' : v ≫ q ≫ π = f)
    (b : Over q {y}) (d : BlowsUp (vanishing T {y}) q)
    (hq : FiniteMap q) (hv : FiniteMap v) (hs : Function.Surjective v.val.base)
    (hy : π.val.base y = x) (ht : y ∈ singular T) :
    level x e < level x e' := by
  refine lt_of_le_not_ge (level_le x e ev e') (fun h => ?_)
  exact not_full b.target b.targetReduced ht hq b.onto d
    (full_of_le e ev e' b.source b.sourceReduced hv hs hy h)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup
