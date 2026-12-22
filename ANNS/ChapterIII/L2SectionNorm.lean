module

public import ANNS.ChapterIII.L2PairingIntegral

/-! # ANNS III.2.107–108. Square-integrability of every representative -/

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

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


open Finset
variable {u v : L2Forms g h p q} {f w : (x : X) → Fibre g h p q x}

theorem Represents.square (hf : Represents g h u f) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) (dV g) ∧ (∫ x,‖f x‖ ^ 2 ∂dV g) = ‖u‖ ^ 2 := by
  obtain ⟨hi,he⟩ := Represents.pair g h hf hf
  simp only [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  refine ⟨hi.re,?_⟩
  rw [← he]
  exact integral_re hi

theorem Represents.mem (hf : Represents g h u f) : MemLp (fun x ↦ ‖f x‖) 2 (dV g) := by
  have hi := (Represents.square g h hf).1
  refine (memLp_two_iff_integrable_sq ?_).mpr hi
  simpa only [Real.sqrt_sq (norm_nonneg _)] using
    Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
