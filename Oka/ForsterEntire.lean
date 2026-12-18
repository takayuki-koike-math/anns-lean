module

public import Oka.AnalyticSpaceCoordinatesAffine

/-! Identification of the structure ring of complex affine space with the ring of ordinary entire functions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace StalkRing RegularSequence SteinFactor AnalyticGerm
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {d : ℕ} {U W : Opens X} {V : Opens (Coordinates.space I)}

open Coordinates

def entire (I : Type) [Fintype I] : Subring ((I → ℂ) → ℂ) where
  carrier := {g | ∀ z, AnalyticAt ℂ g z}
  zero_mem' := fun _ => analyticAt_const
  one_mem' := fun _ => analyticAt_const
  add_mem' ha hb := fun z => (ha z).add (hb z)
  neg_mem' ha := fun z => (ha z).neg
  mul_mem' ha hb := fun z => (ha z).mul (hb z)

def asEntire : Coeff (space I).R ⊤ →+* entire I where
  toFun s := ⟨fun z => (O I).val s (point z),by
    intro z
    obtain ⟨w,h,e⟩ := (euclidean I).localRep (point z) ⊤ trivial s
    have q : Continuous (point (I := I)) := continuous_id.subtype_mk (fun _ => trivial)
    apply h.congr
    filter_upwards [(q.tendsto z).eventually e] with t l
    exact (l trivial).symm⟩
  map_one' := Subtype.ext (funext fun z => map_one ((O I).ev ⟨point z,trivial⟩))
  map_zero' := Subtype.ext (funext fun z => map_zero ((O I).ev ⟨point z,trivial⟩))
  map_add' s t := Subtype.ext (funext fun z => map_add ((O I).ev ⟨point z,trivial⟩) s t)
  map_mul' s t := Subtype.ext (funext fun z => map_mul ((O I).ev ⟨point z,trivial⟩) s t)

theorem entire_bijective : Function.Bijective (asEntire (I := I)) := by
  constructor
  · intro s t h
    apply (O I).ext
    intro x
    exact congrFun (congrArg Subtype.val h) x.val.val
  · intro u
    obtain ⟨s,hs⟩ := (euclidean I).pull ⊤ u.val (fun x _ => u.property x.val)
    exact ⟨s,Subtype.ext (funext fun z => hs ⟨point z,trivial⟩)⟩

def entireEquiv (I : Type) [Fintype I] : Coeff (space I).R ⊤ ≃+* entire I :=
  RingEquiv.ofBijective asEntire entire_bijective
end Oka.Grauert.Forster
