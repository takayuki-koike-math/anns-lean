module

public import ANNS.ChapterI.EllipticSectionSupport
public import ANNS.ChapterI.HodgeFlatPair
public import ANNS.ChapterI.BundleLocalizedTests

/-! # Compact support inside an open set and its coordinate images
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal CoordinatePDE

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)

open Hodge.System

def TestOn (U : Set M) (s : C.compatible) : Prop :=
  ∃ K : Set M,IsCompact K ∧ K ⊆ U ∧ s ∈ C.supported K

variable {C} {s t : C.compatible} {U V : Set M}

theorem TestOn.mono (h : C.TestOn U s) (hUV : U ⊆ V) : C.TestOn V s := by
  obtain ⟨K,hK,h1,h2⟩ := h
  exact ⟨K,hK,h1.trans hUV,h2⟩

theorem TestOn.zero_outside (h : C.TestOn U s) {x : M} (hx : x ∉ U) : C.glue s x = 0 := by
  obtain ⟨_,_,h1,h2⟩ := h
  exact h2 x (fun ht ↦ hx (h1 ht))

theorem TestOn.coord {j : C.Index} (h : C.TestOn (C.chart j).source s) :
    CompactIn (C.chart j).target (C.coordinateValue s j) := by
  obtain ⟨K,hK,h1,h2⟩ := h
  have hk := hK.image_of_continuousOn ((C.chart j).continuousOn.mono h1)
  have hs : C.InChart j (C.chart j '' K) s := fun p hp ↦
    h2 p fun hm ↦ hp ⟨_,⟨p,hm,rfl⟩,(C.chart j).left_inv (h1 hm)⟩
  have ht := (C.chart j).mapsTo.mono_left h1 |>.image_subset
  have hz : tsupport (C.coordinateValue s j) ⊆ C.chart j '' K := by
    apply closure_minimal _ hk.isClosed
    intro y hy
    by_contra hn
    exact hy (funext fun a ↦ C.coordinate_inChart j hs a y hn ht)
  exact ⟨hk.of_isClosed_subset (isClosed_tsupport _) hz,hz.trans ht⟩

theorem testOn_univ : C.TestOn univ s ↔ s ∈ C.compactSections := by
  constructor
  · rintro ⟨K,hK,_,h⟩
    exact ⟨K,hK,h⟩
  · rintro ⟨K,hK,h⟩
    exact ⟨K,hK,subset_univ _,h⟩

end ANNS.SmoothBundle.CoordinateCover
