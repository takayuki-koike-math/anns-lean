module

public import ANNSUedaBridge.FormalModuleInverseImage
public import ANNSUedaBridge.FormalModuleCone

/-! # ANNS IV.2.19. The actual inverse-image diagram and its natural comparison -/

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

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

open ModuleTower
namespace FormalSpace.Completed
open JetStage

variable {M N P : Sh R} {L : Type}

open CategoryTheory.Limits

theorem preserves_towers (R : LocRingSpC) :
    PreservesLimitsOfShape ℕᵒᵖ (additive R) := by
  let T := ComplexGeometry.structureSheaf R
  have : PreservesLimitsOfShape ℕᵒᵖ (additive R ⋙ sheafToPresheaf _ _) :=
    inferInstanceAs (PreservesLimitsOfShape ℕᵒᵖ
      (SheafOfModules.forget.{0} T ⋙ PresheafOfModules.toPresheaf T.obj))
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (sheafToPresheaf _ _)

namespace Powers
/-- This diagram uses the topological inverse image of the analytic
quotients, with no change of scalar ring in the inverse image. -/
abbrev inverseSystem (J : DefiningIdeal R) (M : Sh R) :=
  stages J M ⋙ additive R ⋙ invImage J

def systemIso (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M) :
    inverseSystem J M ≅ system J M ⋙ additive (object J) :=
  NatIso.ofComponents (fun n => inverseImageIso h hj hm n.unop)
    (fun f => restrictionMap_natural J ((stages J M).map f))

def analyticCone (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M) :
    Cone (inverseSystem J M) :=
  (Cone.postcompose (systemIso h hj hm).inv).obj ((additive (object J)).mapCone (cone J M))

theorem analytic_projection (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)
    (n : ℕ) :
    (analyticCone h hj hm).π.app (op n) ≫ restrictionMap J (quotient J M n) =
      (additive (object J)).map (morphism J (proj J M n)) := by
  let e := systemIso h hj hm
  change ((additive (object J)).map (morphism J (proj J M n)) ≫ e.inv.app (op n)) ≫
    e.hom.app (op n) = _
  rw [Category.assoc,e.inv_hom_id_app]
  exact Category.comp_id _

end Powers

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
