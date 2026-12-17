module

public import ANNS.ChapterIII.LogarithmicClass
public import ANNS.ChapterIII.AnalyticLifts

/-! # ANNS III.2.22. Realification of the integral Chern class on the same refinement -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (L : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence
attribute [local instance] OrderedCech.has_ext

def integersReal (X : TopCat.{0}) : GX X ℤ ⟶ GX X ℝ :=
  (locallyConstant X ℤ).map (locallyConstant X ℝ) (Int.castAddHom ℝ)
    (fun hf ↦ IsLocallyConstant.comp hf _)

variable [T2Space X] [ParacompactSpace X]

def realC1 (L : Presentation A V 1) : Hs (GX X ℝ) 2 :=
  Sheaf.H.map (integersReal X) 2 L.c1

namespace LogCover

variable {L} (C : L.LogCover)

theorem c1_real :
    ∃ (z : Comparison.A (GX X ℤ) C.W 2) (hz : Comparison.d (GX X ℤ) C.W 2 z = 0),
      cm C.W (incl X) 2 z = Comparison.d (scalars X) C.W 1 C.logs ∧
        kappa (GX X ℝ) 2 C.total (hm C.W (integersReal X) 2 (cl z hz)) = L.realC1 := by
  obtain ⟨a,ha,he,hc⟩ := C.c1_log
  refine ⟨a,ha,he,?_⟩
  rw [kappa_natural,hc,realC1]

end LogCover


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
