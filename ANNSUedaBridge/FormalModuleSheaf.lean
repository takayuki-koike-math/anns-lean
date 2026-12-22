module

public import ANNSUedaBridge.FormalModuleSections

/-! # ANNS IV.2.19. Completion as a module over the completed structure sheaf -/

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

def groups (J : DefiningIdeal R) (M : Sh R) :
    J.base.Presheaf AddCommGrpCat.{0} where
  obj U := AddCommGrpCat.of (Vectors J M U.unop)
  map i := AddCommGrpCat.ofHom (restrict J M i.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem gluing (J : DefiningIdeal R) (M : Sh R) : (groups J M).IsSheaf :=
  (TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget AddCommGrpCat) _).mpr
    (TopCat.subpresheafToTypes.isSheaf (predicate J M J.support))

/-- IV.2.17. Sections of the completion are families of compatible finite
jets, locally represented by sections of M at each fixed order. -/
def sheaf (J : DefiningIdeal R) (M : Sh R) : Sh (object J) := by
  letI (T : (Opens (object J).space)ᵒᵖ) :
      Module ((ComplexGeometry.structureSheaf (object J)).obj.obj T) ((groups J M).obj T) :=
    inferInstanceAs (Module (Model.Sec J T.unop) (Vectors J M T.unop))
  exact ⟨PresheafOfModules.ofPresheaf (groups J M)
    (fun {_ _} i a s => restrict_smul (J := J) (M := M) i.unop a s), gluing J M⟩


end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
