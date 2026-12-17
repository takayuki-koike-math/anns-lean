module

public import ANNS.ChapterIII.SheafConnecting

/-! # ANNS III.2.22. Dimension shift from the quotient by actual exact forms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y : TopCat.{0}}
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext

open RealComparison

def toFirst (k : ℕ) : P.ClosedReal ⊤ (k+1) →+ Hs (P.cycleSheaf k) 1 :=
  sectionBoundary (P.real_short k)

theorem toFirst_kernel (k : ℕ) :
    (P.exactForms ⊤ (k+1)).toAddSubgroup = (P.toFirst k).ker := by
  ext v
  exact (section_kernel (P.real_short k) v).symm

variable [T2Space X] [ParacompactSpace X]

theorem toFirst_surjective (k : ℕ) : Surjective (P.toFirst k) :=
  section_surjective (P.real_short k) (fun z ↦ P.real_acyclic (n := 0) (k := k) z)

def shiftFirst (k : ℕ) : P.DR ⊤ (k+1) ≃+ Hs (P.cycleSheaf k) 1 :=
  (QuotientAddGroup.quotientAddEquivOfEq (P.toFirst_kernel k)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (P.toFirst k) (P.toFirst_surjective k))

theorem shiftFirst_apply (k : ℕ) (v : P.ClosedReal ⊤ (k+1)) :
    P.shiftFirst k (P.drClass ⊤ (k+1) v) = P.toFirst k v := rfl

def shiftConstants (k : ℕ) : Hs (P.cycleSheaf 1) (k+1) ≃+ Hs (GX X ℝ) (k+2) :=
  AddEquiv.ofBijective (connectingS P.real_short_zero (k+1))
    (positive_bijective P.real_short_zero
      (fun w ↦ P.real_acyclic (k := 0) (n := k) w)
      (fun w ↦ P.real_acyclic (k := 0) (n := k+1) w))

/-- In degree two the representative convention of A.1.5 is minus
the composite of the two connecting morphisms. -/
def deRhamTwo : P.DR ⊤ 2 ≃+ Hs (GX X ℝ) 2 :=
  ((P.shiftFirst 1).trans (P.shiftConstants 0)).trans (AddEquiv.neg _)

theorem deRhamTwo_apply (v : P.ClosedReal ⊤ 2) :
    P.deRhamTwo (P.drClass ⊤ 2 v) =
      -connectingS P.real_short_zero 1 (sectionBoundary (P.real_short 1) v) := rfl


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
