module

public import ANNSUedaBridge.FormalIVQuotientPull
public import ANNSUedaBridge.FormalIVDirectPoint
public import ANNSUedaBridge.FormalTensorCokernel

/-! # ANNS IV.2.16. The unit of the pullback–direct image adjunction is the quotient map -/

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

abbrev pullUnit (D : DefiningIdeal R) (M : Sh R) :
    M ⟶ push D (restrictModule D M) :=
  (Modules.proposition_3_99_ii D.ambient).unit.app M

variable (D : DefiningIdeal R) (M : Sh R)

theorem pullUnit_point (p : D.base) (z : At M p.val) :
    toLocal D (restrictModule D M) p (atMap (pullUnit D M) p.val z) =
      pointUnit D M p z := by
  obtain ⟨A,_,a,s,rfl⟩ := atGerm_exists M (B := ⊤) trivial z
  rw [atGerm_map,pointUnit_germ]
  exact toLocal_germ D (restrictModule D M) p (U := A) a (pulled D s)

theorem pullUnit_onto (p : D.base) : Surjective (atMap (pullUnit D M) p.val) := by
  intro t
  obtain ⟨z,e⟩ := pointUnit_onto D M p (toLocal D (restrictModule D M) p t)
  exact ⟨z,(toLocal_bijective D _ p).1 ((pullUnit_point D M p z).trans e)⟩

theorem pullUnit_zero (p : D.base) (z : At M p.val) :
    atMap (pullUnit D M) p.val z = 0 ↔
      z ∈ D.atPoint p.val • (⊤ : Submodule (LocalRing R p.val) (At M p.val)) := by
  rw [← toLocal_zero D (restrictModule D M) p,pullUnit_point,pointUnit_zero]

theorem pullUnit_epi (a : D.support = univ) : Epi (pullUnit D M) :=
  (TensorStalk.epi_iff (X := R.space.toRingedSpace) _).mpr
    (fun y => pullUnit_onto D M ⟨y,a.ge (mem_univ y)⟩)

end FormalModules

end ANNS.ChapterIV.SteinLimit
