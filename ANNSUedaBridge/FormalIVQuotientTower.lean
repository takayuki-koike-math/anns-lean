module

public import ANNSUedaBridge.FormalIVGermMaps

/-! # ANNS IV.2.16. The Godement sequence as a diagram of towers -/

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

namespace Vanishing

open Oka.Grauert Sequence

abbrev families (R : LocRingSpC) : Sh R ⥤ Sh R :=
  Godement.functor (R := ComplexGeometry.structureSheaf R) (weight R)

theorem rest_id (M : Sh R) : restMap (𝟙 M) = 𝟙 (rest M) := by
  apply (cancel_epi (residue M)).mp
  have e : looseMap (𝟙 M) = 𝟙 (loose M) := (families R).map_id M
  rw [← residue_natural,e,Category.id_comp,Category.comp_id]

theorem rest_comp (f : M ⟶ N) (g : N ⟶ P) :
    restMap (f ≫ g) = restMap f ≫ restMap g := by
  apply (cancel_epi (residue M)).mp
  have e : looseMap (f ≫ g) = looseMap f ≫ looseMap g := (families R).map_comp f g
  rw [← residue_natural,e,Category.assoc,residue_natural,← Category.assoc,
    residue_natural,Category.assoc]

def residues (R : LocRingSpC) : Sh R ⥤ Sh R where
  obj := rest
  map := restMap
  map_id := rest_id
  map_comp := rest_comp

abbrev clouds (T : StageSystem R) := T ⋙ families R

abbrev residual (T : StageSystem R) := T ⋙ residues R

def enter (T : StageSystem R) : T ⟶ clouds T where
  app i := germs (T.obj i)
  naturality _ _ f := germs_natural (T.map f)

def release (T : StageSystem R) : clouds T ⟶ residual T where
  app i := residue (T.obj i)
  naturality _ _ f := residue_natural (T.map f)

theorem enter_release (T : StageSystem R) : enter T ≫ release T = 0 := by
  ext i : 2
  exact cokernel.condition (germs (T.obj i))

end Vanishing

end FormalModules

end ANNS.ChapterIV.SteinLimit
