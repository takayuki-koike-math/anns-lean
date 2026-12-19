module

public import ANNS.ChapterIII.L2Representatives

/-! # ANNS III.2.107–108. Dominated convergence identifies the integral with the completion pairing -/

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

theorem Represents.pair (hf : Represents g h u f) (hw : Represents g h v w) :
    Integrable (fun x ↦ ⟪f x,w x⟫_ℂ) (dV g) ∧
      (∫ x,⟪f x,w x⟫_ℂ ∂dV g) = ⟪u,v⟫_ℂ := by
  obtain ⟨a,B,hB,ha,hf'⟩ := hf
  obtain ⟨b,C,hC,hb,hw'⟩ := hw
  let F (i : ℕ) (x : X) := ⟪atFibre g h p q x (a i),atFibre g h p q x (b i)⟫_ℂ
  have hm (i) : AEStronglyMeasurable (F i) (dV g) := by
    simp only [F,atFibre_inner]
    exact (point_continuous g h _ _).aestronglyMeasurable
  have hl : ∀ᵐ x ∂dV g, Tendsto (fun i ↦ F i x) atTop (𝓝 ⟪f x,w x⟫_ℂ) := by
    filter_upwards [hf',hw'] with x hx hy using hx.1.inner hy.1
  have hd : ∀ᵐ x ∂dV g, ∀ i, ‖F i x‖ ≤ (B*C) x := by
    filter_upwards [hf',hw'] with x hx hy i
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hx.2 i) (hy.2 i)
      (norm_nonneg _) ((norm_nonneg _).trans (hx.2 i)))
  have hi := hB.integrable_mul hC
  refine ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae _ hm hl) ?_,?_⟩
  · filter_upwards [hl,hd] with x hx hb' using
      le_of_tendsto hx.norm (Eventually.of_forall hb')
  · refine tendsto_nhds_unique
      (tendsto_integral_of_dominated_convergence (B*C) hm hi (ae_all_iff.mp hd) hl) ?_
    simpa only [F,atFibre_inner,embed_inner,l2] using ha.inner (𝕜 := ℂ) hb

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
