module

public import ANNS.ChapterIII.AtlasPluriharmonicAlgebra
public import ANNS.ChapterIII.RealPluriharmonicSplit

/-! # ANNS III.2.77. Coordinates on open windows and connected neighborhoods of arbitrary dimension. -/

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

open ANNS.ChapterIII.Pluriharmonic
open scoped ComplexConjugate

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart X} {b : Chart Y}
  {x : X} {f g : X → ℂ} {h : Y → ℂ} {U V : Set X}

open Metric

def coordsOn (a : Chart X) (U : Set X) := a.e.target ∩ a.e.symm ⁻¹' U

theorem open_coords (a : Chart X) (ho : IsOpen U) : IsOpen (coordsOn a U) :=
  a.e.symm.isOpen_inter_preimage ho

theorem mem_coords (hx : x ∈ a.e.source) (hu : x ∈ U) : a.e x ∈ coordsOn a U :=
  ⟨a.e.map_source hx,by rw [mem_preimage,a.e.left_inv hx]; exact hu⟩

theorem good_coords (ha : A.Admits a) (hf : ∀ z ∈ U, A.Good f z) :
    AnalyticOnNhd ℂ (f ∘ a.e.symm) (coordsOn a U) := by
  intro z hz
  have he := (good_iff ha (a.e.map_target hz.1)).mp (hf _ hz.2)
  unfold InChart at he
  rwa [a.e.right_inv hz.1] at he

theorem good_back (ha : A.Admits a) (hx : x ∈ a.e.source)
    {v : H a.dim → ℂ} (hv : AnalyticAt ℂ v (a.e x)) : A.Good (v ∘ a.e) x := by
  apply (good_iff ha hx).mpr
  apply hv.congr
  filter_upwards [a.e.open_target.mem_nhds (a.e.map_source hx)] with z hz
  exact congrArg v (a.e.right_inv hz).symm

theorem connected_window (hx : x ∈ a.e.source) {W : Set (H a.dim)}
    (ho : IsOpen W) (hc : Convex ℝ W) (h : W ⊆ coordsOn a U) (hw : a.e x ∈ W) :
    x ∈ a.e.symm '' W ∧ IsOpen (a.e.symm '' W) ∧ IsConnected (a.e.symm '' W) ∧
      a.e.symm '' W ⊆ U ∧ a.e.symm '' W ⊆ a.e.source ∧ MapsTo a.e (a.e.symm '' W) W := by
  have ht : W ⊆ a.e.target := fun _ hz ↦ (h hz).1
  refine ⟨⟨_,hw,a.e.left_inv hx⟩,a.e.symm.isOpen_image_of_subset_source ho ht,
    (hc.isConnected ⟨_,hw⟩).image _ (a.e.continuousOn_symm.mono ht),?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (h hz).2
  · rintro _ ⟨z,hz,rfl⟩
    exact a.e.map_target (ht hz)
  rintro _ ⟨z,hz,rfl⟩
  rwa [a.e.right_inv (ht hz)]

end Atlas

end ANNS.ChapterIII.ComplexGeometry
