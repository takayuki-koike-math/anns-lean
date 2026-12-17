module

public import ANNS.ChapterIII.RealFormSheaf

/-! # ANNS III.2.22. Detection of smooth local sections by all linear coordinates -/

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

variable {P}

theorem realAt_smooth (v : P.RealForms U k) (a : P.Display)
    {z : H a.dim} (hz : z ∈ a.domain) (hu : a.e.symm z ∈ U)
    (l : Bidegree.Alg a.dim →ₗ[ℂ] ℂ) :
    ContDiffAt ℝ ∞ (fun y ↦ l (realAt v a (a.e.symm y))) z := by
  have ht : z ∈ (a.cut U).domain := ⟨hz.1,a.from_domain hz,hu⟩
  refine ((smooth_coordinate (v.val ⟨a.cut U,a.cut_in _⟩) l).contDiffAt
    ((a.cut U).domain.isOpen.mem_nhds ht)).congr_of_eventuallyEq ?_
  filter_upwards [(a.cut U).domain.isOpen.eventually_mem ht] with y hy
  exact congrArg l (realAt_coord_eq v a hy)

theorem smooth_values {g : P.RealValues} (a : P.Display)
    (h : ∀ z ∈ a.domain, a.e.symm z ∈ U → ∀ l : Bidegree.Alg a.dim →ₗ[ℂ] ℂ,
      ContDiffAt ℝ ∞ (fun y ↦ l (g a (a.e.symm y))) z)
    {z : H a.dim} (hz : z ∈ a.domain) (hu : a.e.symm z ∈ U) :
    ∃ (W : Opens (H a.dim)) (w : Local W), z ∈ W ∧
      ∀ᶠ y in 𝓝 z, g a (a.e.symm y) = evaluate W y w := by
  let W : Opens (H a.dim) := (a.cut U).domain
  have hm : z ∈ W := ⟨hz.1,a.from_domain hz,hu⟩
  have hd (l : Bidegree.Alg a.dim →ₗ[ℂ] ℂ) :
      ContDiffOn ℝ ∞ (fun y ↦ l (g a (a.e.symm y))) W :=
    fun y hy ↦ (h y ⟨hy.1,hy.2.1⟩ hy.2.2 l).contDiffWithinAt
  obtain ⟨v,hv⟩ := (scalarTable W).vector (fun y ↦ g a (a.e.symm y.val)) (fun d ↦
    ⟨ofSmooth _ (hd d),fun y ↦ (ofSmooth_eq _ (hd d) y.property).eq_of_nhds⟩)
  exact ⟨W,v,hm,(W.isOpen.eventually_mem hm).mono fun y hy ↦ (hv ⟨y,hy⟩).symm⟩


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
