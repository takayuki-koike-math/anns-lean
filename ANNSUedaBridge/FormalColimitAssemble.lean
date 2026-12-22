module

public import ANNSUedaBridge.FormalColimitSection

/-! # ANNS IV.2.25. Compatible finite sections form a section of the formal space -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalPrinciple.Change.FormalSpace.Colimit

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence LocRingSpC
open JetStage Tower

variable {R S T : LocRingSpC} {J : DefiningIdeal R}
    {m n : ℕ}

variable (s : Cocone (spaces J))

/-- The target is initially just the inverse limit of the point quotients. -/
def intoFiber (p : J.base) : LocalRing s.pt (baseMap s p) →+* Model.Fiber J p where
  toFun a := ⟨fun n => pointPull s n p a,fun _ _ h => lower_point s h p a⟩
  map_zero' := Tower.ext fun n => map_zero (pointPull s n p)
  map_one' := Tower.ext fun n => map_one (pointPull s n p)
  map_add' _ _ := Tower.ext fun n => map_add (pointPull s n p) _ _
  map_mul' _ _ := Tower.ext fun n => map_mul (pointPull s n p) _ _

variable {U V : Opens s.pt.space}

def coordinate (p : pullOpen s U) : Sections s.pt.space U →+* Model.Fiber J p.val :=
  (intoFiber s p.val).comp (s.pt.space.presheaf.germ U (baseMap s p.val) p.property).hom

def family (t : Sections s.pt.space U) : Model.Family J (pullOpen s U) :=
  fun p => coordinate s p t

theorem family_regular (t : Sections s.pt.space U) :
    Model.Regular J (U:=pullOpen s U) (family s t) :=
  fun p n => atOrder_regular s n t p

/-- Taking the inverse limit on opens does not require the map from a
stalk into its completed fiber to be onto. -/
def sections (U : Opens s.pt.space) : Sections s.pt.space U →+* Model.Sec J (pullOpen s U) where
  toFun t := ⟨family s t,family_regular s t⟩
  map_zero' := Subtype.ext (funext fun p => map_zero (coordinate s p))
  map_one' := Subtype.ext (funext fun p => map_one (coordinate s p))
  map_add' _ _ := Subtype.ext (funext fun p => map_add (coordinate s p) _ _)
  map_mul' _ _ := Subtype.ext (funext fun p => map_mul (coordinate s p) _ _)

theorem value_sections (t : Sections s.pt.space U) (p : J.base) (h : p ∈ pullOpen s U)
    (n : ℕ) :
    level _ n ((sections s U t).val ⟨p,h⟩) =
      pointPull s n p (germAt s.pt (x:=baseMap s p) h t) := rfl

theorem sections_res (i : V ⟶ U) (t : Sections s.pt.space U) :
    sections s V (s.pt.space.presheaf.map i.op t) =
      Model.restrict J ((Opens.map (baseMap s)).map i) (sections s U t) := by
  apply Subtype.ext
  funext p
  exact congrArg (intoFiber s p.val)
    (germAt_res (R:=s.pt) (x:=baseMap s p.val) i.le p.property t)

end FormalPrinciple.Change.FormalSpace.Colimit
end
end ANNS.ChapterIV.JetTopology
