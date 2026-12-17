module

public import ANNS.ChapterIII.SmoothTensorCoordinates
public import ANNS.ChapterIII.TestDualSections
public import ANNS.ChapterIII.OmegaDolbeault

/-! # ANNS III.2.18. Pure bidegrees on a complex manifold and the strong dual test sheaf. -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector TensorProduct

namespace Tangent

open HolBundle.Presentation Bidegree Bidegree.WithFrame
variable {A : Atlas X} (h : A.Pure n) {x : X} {p r : ℕ}

open scoped ComplexConjugate ZeroObject
open SmoothCoordinates

variable (p q : ℕ) (E : Object A r)

/-- The factor E lies between the two exterior powers. -/
abbrev Mixed (x : X) :=
  (valued h p E).V x ⊗[ℂ] Bar ((forms h q).V x)

def mixedCoordinates : SmoothCoordinates h (Mixed h p q E) (n.choose p * r * n.choose q) :=
  (ofHol h (valued h p E).data).tensor (ofHol h (forms h q).data).conjugate

theorem mixedCoordinates_pure (i : (valued h p E).data.I) (j : (forms h q).data.I)
    (v : (valued h p E).V x) (w : (forms h q).V x) :
    (mixedCoordinates h p q E).read (i,j) x (v ⊗ₜ[ℂ] Bar.star w) =
      SmoothCoordinates.pack _ _
        ((valued h p E).data.read i x v ⊗ₜ[ℂ] conj ((forms h q).data.read j x w)) :=
  read_pure (ofHol h (valued h p E).data) (ofHol h (forms h q).data).conjugate i j v (Bar.star w)

abbrev testFrames := mixedCoordinates h (n-p) (n-q) (Dual.bundle E.data)

variable [T2Space X] [SecondCountableTopology X]

def currents : TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of X) :=
  if p ≤ n ∧ q ≤ n then (testFrames h p q E).currentSheaf else 0

theorem currents_eq (hp : p ≤ n) (hq : q ≤ n) :
    currents h p q E = (testFrames h p q E).currentSheaf := by
  simp [currents,hp,hq]

theorem currents_outside (hk : n < p ∨ n < q) : currents h p q E = 0 :=
  by rw [currents,ite_eq_right (by omega)]

abbrev scalarCurrents := currents h p q (Line.trivial A)

end Tangent


end ANNS.ChapterIII.ComplexGeometry
