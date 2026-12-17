module

public import ANNS.ChapterIII.DeRhamDimensionShift

/-! # ANNS III.2.22. The comparison on representatives, with the degree-two sign in A.1.5 -/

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

variable [T2Space X] [ParacompactSpace X] {ι : Type} {Q : ι → Opens X}

theorem cech_deRham_two (hQ : iSup Q = ⊤) (v : P.ClosedReal ⊤ 2)
    (z : Comparison.A (GX X ℝ) Q 2) (hz : Comparison.d (GX X ℝ) Q 2 z = 0)
    (b : Comparison.A (P.realSheaf 1) Q 0)
    (c : Comparison.A (P.realSheaf 0) Q 1)
    (hb : cm Q (P.toClosed 1) 0 b = augmentation (P.cycleSheaf 2) Q v)
    (hc : cm Q (P.includeClosed 1) 1 (cm Q (P.toClosed 0) 1 c) =
      -Comparison.d (P.realSheaf 1) Q 0 b)
    (he : cm Q P.constants 2 z = Comparison.d (P.realSheaf 0) Q 1 c) :
    P.deRhamTwo (P.drClass ⊤ 2 v) = kappa (GX X ℝ) 2 hQ (cl z hz) := by
  let a := cm Q (P.toClosed 0) 1 c
  have ha : Comparison.d (P.cycleSheaf 1) Q 1 a = 0 :=
    shift_closed (T := P.constantSequence) c z he.symm
  have hu : cm Q (P.toClosed 1) 0 (-b) = augmentation (P.cycleSheaf 2) Q (-v) := by
    rw [map_neg,hb,map_neg]
  have ht : cm Q (P.includeClosed 1) 1 a = Comparison.d (P.realSheaf 1) Q 0 (-b) := by
    rw [map_neg]; exact hc
  have h₁ : kappa (P.cycleSheaf 1) 1 hQ (cl a ha) =
      sectionBoundary (P.real_short 1) (-v) :=
    boundary_on_sections (P.real_short 1) hQ _ _ hu a ha ht
  have h₂ : kappa (GX X ℝ) 2 hQ (cl z hz) =
      connectingS P.real_short_zero 1 (kappa (P.cycleSheaf 1) 1 hQ (cl a ha)) :=
    boundary_lift P.real_short_zero hQ a ha c rfl z hz he
  rw [h₂,h₁,map_neg,map_neg,P.deRhamTwo_apply]


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
