module

public import ANNSUedaBridge.FormalIVStageUnit

/-! # ANNS IV.2.16. The ring action on stalks of a direct image -/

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

variable (D : DefiningIdeal R) (E : Sh D.object) (p : D.base)

theorem toLocal_smul (a : LocalRing R p.val) (z : At (push D E) p.val) :
    toLocal D E p (a • z) = scale D.object E p (scalarAt D p a) (toLocal D E p z) := by
  obtain ⟨U,u,t,rfl⟩ := R.space.presheaf.exists_germ_eq a
  obtain ⟨A,i,b,s,rfl⟩ := atGerm_exists (push D E) u z
  let c : Ringed.Sections R.space A := R.space.presheaf.map (homOfLE i).op t
  rw [← germAt_res (R := R) i b t,← atGerm_smul]
  change toLocal D E p (atGerm (push D E) b (c • s)) =
    scale D.object E p (D.germRestrict p (germAt R b c)) (toLocal D E p (atGerm (push D E) b s))
  rw [D.germRestrict_apply,toLocal_germ D E p (U := A) b s]
  exact (toLocal_germ D E p (U := A) b (D.restriction A c • (show Coherence.Sec E (D.pre A) from s))).trans
    (atGerm_smul (R := D.object) (M := E) (x := p) (B := D.pre A)
      b (D.restriction A c) s)

theorem toLocal_map {F : Sh D.object} (f : E ⟶ F) (z : At (push D E) p.val) :
    toLocal D F p (atMap ((Modules.direct D.ambient).map f) p.val z) =
      atMap (R := D.object) f p (toLocal D E p z) := by
  obtain ⟨U,_,b,s,rfl⟩ := atGerm_exists (push D E) (B := ⊤) trivial z
  rw [atGerm_map,toLocal_germ D E p (U := U) b s,atGerm_map]
  exact toLocal_germ D F p (U := U) b (f.val.app (op (D.pre U)) s)

end FormalModules

end ANNS.ChapterIV.SteinLimit
