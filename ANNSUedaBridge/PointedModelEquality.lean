module

public import ANNSUedaBridge.PointedModelGerm

/-! # ANNS IV.1.13. Equality of pointed maps as ordinary function germs -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open QuotientCoherence Coherence LocRingSpC
open Cartier.Pullback Resolution
open JetTopology.FormalPrinciple.Change

attribute [local instance] OpenLift.incl_open

namespace RedCpxSp

open ANM
variable {A B C : RedCpxSp} {x : A.X.space} {y : B.X.space} {z : C.X.space}

theorem agree_iff_eventuallyEq (r s : PointRep x y) :
    r.Agree s ↔ extendMap r =ᶠ[𝓝 x] extendMap s := by
  constructor
  · rintro ⟨U,c,h,k,e⟩
    filter_upwards [U.isOpen.eventually_mem (c (mem_point x))] with p hp
    have t := congrArg (fun m : A.X.restrict U ⟶ B.X => m.val.base ⟨p,hp⟩) e
    exact (restricted_value r h ⟨p,hp⟩).symm.trans
      (t.trans (restricted_value s k ⟨p,hp⟩))
  · intro e
    obtain ⟨D,t,d,b⟩ := eventually_nhds_iff.mp e
    let U := (⟨D,d⟩ : Opens A.X.space) ⊓ r.dom ⊓ s.dom
    have c : (A.atPoint x).support ⊆ U :=
      point_covers.mpr ⟨⟨b,r.covers (mem_point x)⟩,s.covers (mem_point x)⟩
    have h : U ≤ r.dom := inf_le_left.trans inf_le_right
    have k : U ≤ s.dom := inf_le_right
    refine ⟨U,c,h,k,?_⟩
    apply ext_on_open (A:=A) (U:=U)
    intro p
    exact (restricted_value r h p).trans
      ((t p.val p.property.1.1).trans (restricted_value s k p).symm)

theorem toMapGerm_eq (r s : PointRep x y) : toMapGerm r = toMapGerm s ↔ r.Agree s := by
  rw [Subtype.ext_iff,agree_iff_eventuallyEq]
  exact Filter.Germ.coe_eq

def germOf (f : A.atPoint x ⟶ B.atPoint y) : MapGerm x y :=
  Quotient.liftOn (show ANM.Germ (A.atPoint x) (B.atPoint y) from f)
    toMapGerm (fun r s => (toMapGerm_eq r s).mpr)

theorem germOf_arrow (r : PointRep x y) : germOf r.arrow = toMapGerm r := rfl

theorem germOf_injective (x : A.X.space) (y : B.X.space) :
    Injective (germOf (x:=x) (y:=y)) := by
  intro f g e
  obtain ⟨r,rfl⟩ := representative f
  obtain ⟨s,rfl⟩ := representative g
  exact Rep.arrow_eq.mpr ((toMapGerm_eq r s).mp e)

end RedCpxSp
end
end ANNS.ChapterIV