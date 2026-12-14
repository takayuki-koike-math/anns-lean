module

public import ANNS.ChapterI.MVLow
public import ANNS.ChapterI.SingularSubdivisionSmall
public import ANNS.ChapterI.SmallSingularSubsetIso
public import ANNS.ChapterI.SingularHomology

/-! # Two-set open covers and actual integer homology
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


abbrev coeff := ModuleCat.of ℤ (ULift.{u} ℤ)

def localIso (n : ℕ) :
    (chains coeff (inSubset X U)).homology n ≅ IntegralSingularHomology U n :=
  (homologyMapIso (((SSet.chainComplexFunctor _).obj coeff).mapIso (subsetIso X U)) n).symm

def overlapIso (n : ℕ) :
    (chains coeff (inSubset X U ⊓ inSubset X V)).homology n ≅
      IntegralSingularHomology ↥(U ∩ V) n := by
  rw [← inSubset_inter]
  exact localIso _ _ n

def pair (b : Bool) : Set X := if b then U else V

theorem pair_eq : cover X (pair X U V) = inSubset X U ⊔ inSubset X V := by
  apply le_antisymm
  · apply iSup_le
    intro b
    cases b
    · exact le_sup_right
    · exact le_sup_left
  · exact sup_le (inSubset_le_cover X (pair X U V) true)
      (inSubset_le_cover X (pair X U V) false)

variable (hu : IsOpen U) (hv : IsOpen V) (hc : U ∪ V = univ)

include hu hv hc

def unionData : SubcomplexSubdivision.Data (inSubset X U ⊔ inSubset X V) := by
  rw [← pair_eq]
  apply SingularSubdivision.data
  · rintro (_|_)
    · exact hv
    · exact hu
  · intro x
    rcases (show x ∈ U ∪ V by rw [hc]; trivial) with hx|hx
    · exact ⟨true,hx⟩
    · exact ⟨false,hx⟩

def unionIso (n : ℕ) :
    (chains coeff (inSubset X U ⊔ inSubset X V)).homology n ≅
      IntegralSingularHomology X n :=
  (SubcomplexSubdivision.homologyEquiv _ (unionData X U V hu hv hc) n).toModuleIso

end ANNS.MayerVietoris
