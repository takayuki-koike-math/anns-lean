module

public import ANNS.ChapterI.MVCover

/-! # Singular Mayer–Vietoris boundary and the suspension isomorphism
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Simplicial Classical
universe u v w

namespace ANNS.MayerVietoris

open SmallSingular ANNS.AlgebraicTopology
variable (X : Type u) [TopologicalSpace X] (U V : Set X)


variable (hu : IsOpen U) (hv : IsOpen V) (hc : U ∪ V = univ)

/-- The actual connecting morphism in the integral singular Mayer–Vietoris sequence. -/
def boundary (n : ℕ) :
    IntegralSingularHomology X (n+1) ⟶ IntegralSingularHomology ↥(U ∩ V) n :=
  (unionIso X U V hu hv hc (n+1)).inv ≫ connect coeff.{u} (inSubset X U) (inSubset X V) n ≫ (overlapIso X U V n).hom

theorem local_zero [ContractibleSpace U] (i : ℕ) (hi : i ≠ 0) :
    IsZero ((chains coeff.{u} (inSubset X U)).homology i) :=
  (integralSingularHomology_isZero_of_contractible U i hi).of_iso (localIso X U i)

variable [ContractibleSpace U] [ContractibleSpace V]

/-- An open cover by two contractible sets shifts positive homology by one. -/
def shift (n : ℕ) (hn : n ≠ 0) :
    IntegralSingularHomology X (n+1) ≅ IntegralSingularHomology ↥(U ∩ V) n :=
  (unionIso X U V hu hv hc (n+1)).symm ≪≫
    connectIso coeff.{u} (inSubset X U) (inSubset X V) n
      (fun i hi ↦ local_zero X U i (ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hn) hi)))
      (fun i hi ↦ local_zero X V i (ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hn) hi))) ≪≫
    overlapIso X U V n

theorem shift_hom (n : ℕ) (hn : n ≠ 0) :
    (shift X U V hu hv hc n hn).hom = boundary X U V hu hv hc n := rfl

end ANNS.MayerVietoris
