module

public import ANNS.ChapterIII.ChartEnergy

/-! # ANNS III.2.107. An L² extension for any smooth compactly supported family of linear probes -/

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

namespace DisplayProbe

open TensorProduct


open scoped SchwartzMap
open Friedrichs LineDeriv
variable {a : P.Inside ⊤}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]

theorem make_readout (R : Tests P p q →ₗ[ℂ] H a.val.dim → ℂ)
    (hk : IsCompact K) (ha : K ⊆ a.val.base) (hf : ∀ u, ChartFunction a K (R u))
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ u z, z ∈ a.val.domain → a.val.e.symm z ∈ K →
      ‖R u z‖ ^ 2 ≤ C * energy g h a u z) :
    ∃ T : L2Forms g h p q →L[ℂ] L a.val.dim, ∀ v : Tests P p q,
      T (embed g h p q v) =ᵐ[MeasureTheory.volume] clip a (R v) := by
  let D := fun v ↦ asLp ((hf v).toFactor hk ha)
  have hd (v) : D v =ᵐ[MeasureTheory.volume] clip a (R v) := asLp_ae _
  let S : Tests P p q →ₗ[ℂ] L a.val.dim := {
    toFun := D
    map_add' := fun v w ↦ by
      apply Lp.ext
      filter_upwards [hd (v+w),hd v,hd w,Lp.coeFn_add (D v) (D w)] with z hz hv hw he
      rw [hz,he,Pi.add_apply,hv,hw,map_add]
      by_cases h : z ∈ a.val.domain <;> simp [clip,h]
    map_smul' := fun c v ↦ by
      apply Lp.ext
      filter_upwards [hd (c • v),hd v,Lp.coeFn_smul c (D v)] with z hz hv he
      rw [hz,RingHom.id_apply,he,Pi.smul_apply,hv,map_smul]
      by_cases h : z ∈ a.val.domain <;> simp [clip,h] }
  obtain ⟨C,hC,he⟩ := hb
  obtain ⟨T,hT⟩ := extends_tests g h S
    ⟨Real.sqrt C,fun v ↦ clip_bound g h v hk ha (hf v) hC (he v)⟩
  exact ⟨T,fun v ↦ by rw [hT]; exact hd v⟩

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
