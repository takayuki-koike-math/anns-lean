module

public import ANNS.ChapterIII.L2Representatives

/-! # ANNS III.2.107–108. Linearity of representatives and independence of null sets -/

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

theorem Represents.sub (hf : Represents g h u f) (hw : Represents g h v w) :
    Represents g h (u-v) (fun x ↦ f x-w x) := by
  obtain ⟨a,B,hB,ha,hf'⟩ := hf
  obtain ⟨b,C,hC,hb,hw'⟩ := hw
  refine ⟨fun i ↦ a i - b i,_,hB.add hC,?_,?_⟩
  · simp only [_root_.map_sub (embed g h p q)]
    exact ha.sub hb
  filter_upwards [hf',hw'] with x hx hy
  simp only [_root_.map_sub (atFibre g h p q x)]
  refine ⟨hx.1.sub hy.1,fun i ↦ ?_⟩
  exact (norm_sub_le _ _).trans (add_le_add (hx.2 i) (hy.2 i))

theorem Represents.smul (hf : Represents g h u f) (c : ℂ) :
    Represents g h (c • u) (fun x ↦ c • f x) := by
  obtain ⟨a,B,hB,ha,hf'⟩ := hf
  refine ⟨fun i ↦ c • a i,_,hB.const_mul ‖c‖,?_,?_⟩
  · simp only [_root_.map_smul]
    exact tendsto_const_nhds.smul ha
  filter_upwards [hf'] with x hx
  simp only [_root_.map_smul]
  refine ⟨tendsto_const_nhds.smul hx.1,fun i ↦ ?_⟩
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hx.2 i) (norm_nonneg _)

theorem Represents.congr (hf : Represents g h u f) (he : ∀ᵐ x ∂dV g, f x = w x) :
    Represents g h u w := by
  obtain ⟨a,B,hB,ha,hf'⟩ := hf
  refine ⟨a,B,hB,ha,?_⟩
  filter_upwards [hf',he] with x hx hy
  rwa [← hy]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
