module

public import ANNSUedaBridge.ClosedSteinSquare

/-! # ANNS IV.2.17. Effect of a second closed immersion on sections -/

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

namespace ClosedFormal
open JetStage

open FormalSpace.Completed ModuleTower Cartier.Pullback
variable {S T : LocRingSpC} {M N : Sh R}

open Oka.Grauert Oka.Stein FormalSpace.OpenTower

abbrev SteinAt (h : Intrinsic.IsFormal R) (B : Opens R.space) (n : ℕ) :=
  SteinOpen (ThickModel.functions (h.finite n)) ((layer R n).pre B)

theorem iso_surjective (e : M ≅ N) (B : Opens R.space) :
    Surjective (e.hom.val.app (op B)) := by
  intro s
  exact ⟨e.inv.val.app (op B) s,apply_comp _ _ _ e.inv_hom_id B s⟩

theorem iso_zero (e : M ≅ N) (B : Opens R.space) (t : Coherence.Sec N B) :
    e.inv.val.app (op B) t = 0 ↔ t = 0 := by
  have h : e.inv.val.app (op B) 0 = 0 := map_zero (e.inv.val.app (op B)).hom
  exact (iff_of_eq (congrArg (fun y => e.inv.val.app (op B) t = y) h.symm)).trans
    (apply_injective e B).eq_iff

theorem after_surjective (f : M ⟶ N) {P : Sh R} (e : N ≅ P)
    (l : Surjective (f.val.app (op B))) :
    Surjective ((f ≫ e.hom).val.app (op B)) :=
  (iso_surjective e B).comp l

theorem after_zero (f : M ⟶ N) {P : Sh R} (e : N ≅ P)
    (s : Coherence.Sec M B) :
    (f ≫ e.hom).val.app (op B) s = 0 ↔ f.val.app (op B) s = 0 :=
  iso_zero e.symm B _

theorem again_surjective (D : DefiningIdeal R) (H : DefiningIdeal D.object)
    (l : Surjective (H.restriction (D.pre B))) :
    Surjective ((again D.inclusionMap H.inclusionMap).val.app (op B)) :=
  fun s => l s

abbrev asRing (J : DefiningIdeal R) (B : Opens R.space)
    (s : Coherence.Sec (closedModule J) B) : Ringed.Sections J.object.space (J.pre B) := s

theorem again_zero (D : DefiningIdeal R) (H : DefiningIdeal D.object)
    (B : Opens R.space) (s : Coherence.Sec (closedModule D) B) :
    (again D.inclusionMap H.inclusionMap).val.app (op B) s = 0 ↔
      asRing D B s ∈ H.onOpen (D.pre B) := H.kernel_iff _


end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
