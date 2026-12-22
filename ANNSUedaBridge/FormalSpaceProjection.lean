module

public import ANNSUedaBridge.FormalSpaceLimit

/-! # ANNS IV.2.18. The projection of the formal structure sheaf on each genuine analytic thickening -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change
variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
  {x : R.space} {m n : ℕ}

open Tower
namespace FormalSpace
open JetStage


variable {A B : Opens J.base} {p : J.base}

variable (J)

variable (n : ℕ)

abbrev center : (thick J n).base ⟶ J.base :=
  sameCenter (R:=R) (thick_support J n)

abbrev centerPre (A : Opens J.base) := (Opens.map (center J n)).obj A

def cut (A : Opens J.base) : Model.Sec J A →+* JetStage.Sec J n (centerPre J n A) where
  toFun s := ⟨fun q => level _ n (s.val ⟨center J n q.val,q.property⟩),by
    intro q
    obtain ⟨L,r,b,t⟩ := s.property ⟨center J n q.val,q.property⟩ n
    refine ⟨L,r,b,?_⟩
    filter_upwards [(center J n).hom.continuous.continuousAt (x:=q.val) |>.eventually t] with y v
    exact fun h k => v h k⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero (level _ n))
  map_one' := Subtype.ext (funext fun _ => map_one (level _ n))
  map_add' _ _ := Subtype.ext (funext fun _ => map_add (level _ n) _ _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul (level _ n) _ _)

def project (A : Opens J.base) : Model.Sec J A →+* (thick J n).ring (centerPre J n A) :=
  (quotientSections J n _).toRingHom.comp (cut J n A)

theorem project_analytic (B : Opens R.space) (s : Ringed.Sections R.space B) :
    project J n (J.pre B) (Model.restrictAnalytic J J.support B s) =
      (thick J n).restriction B s := rfl

def reduceMorphism :
    (space J).presheaf ⟶
      (TopCat.Presheaf.pushforward CommRingCat (center J n)).obj (thick J n).presheaf where
  app A := CommRingCat.ofHom (project J n A.unop)
  naturality := by intros; rfl

def reduceMap : (thick J n).ringed ⟶ (space J).toRingedSpace :=
  definition_3_92 (center J n) (ObjectProperty.homMk (reduceMorphism J n))

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
