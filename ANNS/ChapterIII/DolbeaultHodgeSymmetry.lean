module

public import ANNS.ChapterIII.CanonicalHodgeDecomposition
public import ANNS.ChapterIII.HodgeTypeImage
public import ANNS.ChapterIII.TwistedDeRhamTheorem

/-! # ANNS III.2.126. Hodge symmetry on Dolbeault classes, and both isomorphisms in the corollary -/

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

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)


namespace DeRham
variable {l a d : ℕ}
set_option synthInstance.maxHeartbeats 240000

variable [T2Space X] [CompactSpace X]
open Dolbeault

def symmetry (hg : g.Kahler) (p q : ℕ) :
    Dol P p q ≃ₗ⋆[ℂ] Dol (Dual.bundle P).data q p :=
  ((harmonicIso g u.metric p q).symm.trans (conjugateDual g u hg p q)).trans
    (harmonicIso g u.dual.metric q p)

def scalarSymmetry (hg : g.Kahler) (p q : ℕ) :
    Dol (ProductBundle.bundle A 1) p q ≃ₗ⋆[ℂ] Dol (ProductBundle.bundle A 1) q p :=
  let u := IsUnitaryFlat.trivial A 1
  ((harmonicIso g u.metric p q).symm.trans (conjugateScalar g hg p q)).trans
    (harmonicIso g u.metric q p)

theorem corollary_2_126 (hg : g.Kahler) (k p q : ℕ) :
    Nonempty (Group u k ≃ₗ[ℂ] DolPieces P k) ∧
    Nonempty (Group u k ≃ₗ[ℂ]
      (ANNS.ChapterII.LocalDeRham.H (TopCat.of X) k).obj (flatSheaf u b)) ∧
    Nonempty (Dol P p q ≃ₗ⋆[ℂ] Dol (Dual.bundle P).data q p) ∧
    Nonempty (Dol (ProductBundle.bundle A 1) p q ≃ₗ⋆[ℂ] Dol (ProductBundle.bundle A 1) q p) ∧
    ∀ (g' : Fundamental.Metric b) (hg' : g'.Kahler),
      decomposition g u hg k = decomposition g' u hg' k :=
  ⟨⟨(decomposition g u hg k).symm⟩,⟨(sheafComparison u b k).symm⟩,
    ⟨symmetry g u hg p q⟩,⟨scalarSymmetry g hg p q⟩,fun g' h' ↦ metric_independent g u hg g' h' k⟩

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
