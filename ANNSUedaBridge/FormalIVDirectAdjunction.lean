module

public import ANNSUedaBridge.FormalIVDirectIso

/-! # ANNS IV.2.16. Full faithfulness of finite closed embeddings -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
namespace FormalModules
variable {R : LocRingSpC} {M N P : Sh R} {x : R.space} {U V W : Opens R.space}
variable {n m : ℕ} {I J : Type} [Fintype I] [Fintype J]

theorem counit_iso (D : DefiningIdeal R) (a : D.support = univ) (E : Sh D.object) :
    IsIso ((Modules.proposition_3_99_ii D.ambient).counit.app E) := by
  let F := Modules.direct D.ambient
  let d := Modules.proposition_3_99_ii D.ambient
  let g := F.map (d.counit.app E)
  let f := d.unit.app (F.obj E)
  have e : f ≫ g = 𝟙 _ := d.right_triangle_components E
  have : Epi f := pullUnit_epi D _ a
  have t : g ≫ f = 𝟙 _ := by
    apply (cancel_epi f).mp
    rw [← Category.assoc,e,Category.id_comp]
    exact (Category.comp_id f).symm
  have : IsIso ((Modules.direct D.ambient).map
      ((Modules.proposition_3_99_ii D.ambient).counit.app E)) := ⟨f,t,e⟩
  exact push_reflects D _

def fullDirect (D : DefiningIdeal R) (a : D.support = univ) :
    (Modules.direct D.ambient).FullyFaithful := by
  let d := Modules.proposition_3_99_ii D.ambient
  have : ∀ E, IsIso (d.counit.app E) := fun E => counit_iso D a E
  have : IsIso d.counit := NatIso.isIso_of_isIso_app _
  exact d.fullyFaithfulROfIsIsoCounit

end FormalModules

end ANNS.ChapterIV.SteinLimit
