module

public import ANNSUedaBridge.FormalClosedKernel
public import ANNSUedaBridge.FormalModuleCone

/-! # ANNS IV.2.17. The quotient of the ambient cyclic module and the actual finite space -/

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

open CategoryTheory.Limits

abbrev quotient (J : DefiningIdeal R) (n : ℕ) :=
  Powers.quotient (Intrinsic.ideal R) (closedModule J) n

abbrev reduce (J : DefiningIdeal R) (n : ℕ) : closedModule J ⟶ quotient J n :=
  Powers.proj (Intrinsic.ideal R) (closedModule J) n

abbrev down (J : DefiningIdeal R) (d : m ≤ n) : quotient J n ⟶ quotient J m :=
  Powers.down (Intrinsic.ideal R) (closedModule J) d

def levelIso (J : DefiningIdeal R) (n : ℕ) : quotient J n ≅ finiteModule J n :=
  Constraint.quotientIso _ (toLevel J n) (level_kernel J n)

theorem reduce_iso (J : DefiningIdeal R) (n : ℕ) :
    reduce J n ≫ (levelIso J n).hom = toLevel J n :=
  Constraint.quotientIso_hom _ _ (level_kernel J n)

theorem level_inv (J : DefiningIdeal R) (n : ℕ) :
    toLevel J n ≫ (levelIso J n).inv = reduce J n := by
  rw [← reduce_iso,Category.assoc,Iso.hom_inv_id,Category.comp_id]

theorem reduce_down (J : DefiningIdeal R) (d : m ≤ n) :
    reduce J n ≫ down J d = reduce J m :=
  Powers.proj_down _ _ d

theorem reduce_kernel (J : DefiningIdeal R) (n : ℕ) (x : R.space) (z : At (closedModule J) x) :
    atMap (reduce J n) x z = 0 ↔ z ∈ Powers.condition (Intrinsic.ideal R) (closedModule J) n x := by
  rw [← level_kernel,← reduce_iso]
  have q : atMap (reduce J n ≫ (levelIso J n).hom) x z =
      atMap (levelIso J n).hom x (atMap (reduce J n) x z) :=
    TensorStalk.pointMap_comp (X:=R.space.toRingedSpace) _ _ z
  rw [q,← map_zero (atMap (levelIso J n).hom x)]
  exact (at_injective (levelIso J n).hom x).eq_iff.symm

end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
