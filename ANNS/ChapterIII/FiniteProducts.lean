module

public import ANNS.ChapterIII.FiniteProductCharts
public import ANNS.ChapterIII.ManifoldDimension

/-! # ANNS III.2.3(iv). Finite products and their holomorphic maps -/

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

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

variable {ι : Type} [Fintype ι] {T : ι → Type} [∀ i, TopologicalSpace (T i)]

variable (D : ∀ i, Atlas (T i))

def family : Atlas (∀ i, T i) where
  chart z := Chart.family fun i ↦ (D i).chart (z i)
  mem _ := Chart.mem_family.mpr fun i ↦ (D i).mem _
  transition p q _ h h' := Chart.family_change (fun i ↦
    (D i).transition (p i) (q i) (Chart.mem_family.mp h i) (Chart.mem_family.mp h' i)) h

theorem eval (i : ι) : (family D).Regular (D i) (fun z ↦ z i) :=
  fun z ↦ Chart.eval i ((family D).mem z)

theorem family_iff {f : X → ∀ i, T i} :
    A.RegularAt (family D) f x ↔ ∀ i, A.RegularAt (D i) (fun t ↦ f t i) x :=
  ⟨fun h i ↦ (eval D i (f x)).comp h,fun h ↦ Chart.family_intro h⟩

theorem family_dim (z : ∀ i, T i) : (family D).dim z = ∑ i, (D i).dim (z i) := rfl

theorem family_pure {d : ι → ℕ} (hd : ∀ i, (D i).Pure (d i)) :
    (family D).Pure (∑ i, d i) :=
  fun z ↦ Finset.sum_congr rfl fun i _ ↦ hd i (z i)

theorem example_2_3_finite [∀ i, T2Space (T i)] [∀ i, SecondCountableTopology (T i)] :
    IsComplexManifold (family D).object := (family D).manifold

end Atlas

end ANNS.ChapterIII.ComplexGeometry
