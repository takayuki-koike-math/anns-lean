module

public import ANNS.ChapterIII.BundlePartitionWeights
public import ANNS.ChapterIII.LocalFormStokes
public import ANNS.ChapterIII.DifferentialLocality

/-! # ANNS III.2.105. Compact support and locality of d and its two components for base forms -/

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


def part (s : Side) (α : P.BaseForm U) : P.BaseForm U where
  val a := onForms a.val.domain s (α.val a)
  change a c ha hc e := by
    rw [α.change a c ha hc e]
    exact ((a.substitution c e).formula_125 s _).symm


/-- Vanishing off K in every display, for all homogeneous components. -/
def Carried (α : P.BaseForm U) (K : Set X) : Prop :=
  ∀ (a : P.Inside U) (z : H a.val.dim), z ∈ a.val.domain → a.val.e.symm z ∉ K →
    Bidegree.evaluate a.val.domain z (α.val a) = 0

theorem Carried.exterior {α : P.BaseForm U} (ha : Carried α K)
    (hk : IsClosed K) : Carried α.exterior K := by
  intro a z hz ht
  apply exterior_zero hz
  have h := (a.val.e.continuousAt_symm hz.1).eventually
    (hk.isOpen_compl.eventually_mem ht)
  filter_upwards [a.val.domain.isOpen.mem_nhds hz,h] with y hy he
  exact ha a y hy he

theorem Carried.part {α : P.BaseForm U} (ha : Carried α K) (s : Side)
    (hk : IsClosed K) : Carried (Hodge.part s α) K := by
  intro a z hz ht
  apply derived_zero hz
  have h := (a.val.e.continuousAt_symm hz.1).eventually
    (hk.isOpen_compl.eventually_mem ht)
  filter_upwards [a.val.domain.isOpen.mem_nhds hz,h] with y hy he
  exact ha a y hy he

theorem Carried.value_zero {α : P.BaseForm ⊤} (ha : Carried α K) (y : X) (hy : y ∉ K) :
    value g α y = 0 := by
  obtain ⟨a,h⟩ := inside P (U := ⊤) (show y ∈ (⊤ : Opens X) from trivial)
  have h' := ha a _ (a.val.to_domain h) (by rwa [a.val.e.left_inv (a.val.source h)])
  rw [value_eq g α a h,localDensity,quotient,h',map_zero,zero_div]

theorem scale_carried (α : P.BaseForm U) {f : X → ℂ} (hf : P.SmoothOn U f)
    (he : ∀ y ∉ K, f y = 0) :
    Carried (scale α hf) K := by
  intro a z hz ht
  rw [scale_apply α hf a hz,he _ ht,zero_smul]

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

theorem Carried.integrable [T2Space X] {α : P.BaseForm ⊤} (ha : Carried α K) (hk : IsCompact K) :
    Integrable (value g α) (dV g) :=
  (value_continuous g α).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hk (Carried.value_zero g ha))

theorem chart_stokes [T2Space X] (s : Side) (α : P.BaseForm ⊤)
    (ha : Carried α K) (hk : IsCompact K) (a : P.Inside ⊤) (he : K ⊆ a.val.base) :
    integral g (part s α) = 0 := by
  have hi : K ⊆ a.val.e.source := he.trans a.val.source
  have hc := hk.image_of_continuousOn (a.val.e.continuousOn.mono hi)
  have ht : a.val.e '' K ⊆ (a.val.domain : Set _) := by
    rintro _ ⟨y,hy,rfl⟩
    exact a.val.to_domain (he hy)
  have hv := (derived_integral (α.val a) hc ht
    (fun z hz h ↦ ha a z hz (fun h' ↦ h ⟨_,h',a.val.e.right_inv hz.1⟩)) s (density _)).2
  rw [integral_chart g _ a (fun y hy ↦ Carried.value_zero g (ha.part s hk.isClosed) y
    (fun h ↦ hy (he h)))]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (show ∀ z ∉ a.val.domain, density _ (Bidegree.evaluate a.val.domain z
      ((part s α).val a)) = 0 from fun z hz ↦ by
        rw [← component_eval]
        exact (Bidegree.component (density _) ((part s α).val a)).property.2 z hz)]
  exact mul_eq_zero_of_right _ hv

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
