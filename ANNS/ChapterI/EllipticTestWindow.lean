module

public import ANNS.ChapterI.EllipticTestOn
public import ANNS.ChapterI.EllipticGramUpper

/-! # L² coordinates of compactly supported test sections in a single frame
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
variable (j : C.Index) (K : Compacts (Chart n)) (hk : (K : Set (Chart n)) ⊆ (C.chart j).target)


def testWindow : Submodule ℂ C.compactSections :=
  (C.supported ((C.chart j).symm '' (K : Set (Chart n)))).comap C.compactSections.subtype

theorem testWindow_inChart (s : C.testWindow j K) : C.InChart j K s.val.val := s.property

include hk in
theorem testWindow_on (s : C.testWindow j K) : C.TestOn (C.chart j).source s.val.val :=
  ⟨_,K.isCompact.image_of_continuousOn ((C.chart j).continuousOn_symm.mono hk),
    ((C.chart j).symm.mapsTo.mono_left hk).image_subset,s.property⟩

def windowComponent (a : Fin r) : C.testWindow j K →ₗ[ℂ] SmoothSupported.Space K where
  toFun s := by
    have hz := fun y hy ↦ C.coordinate_inChart j (C.testWindow_inChart j K s) a y hy hk
    refine ⟨fun y ↦ C.coordinateValue s.val.val j y a,?_,hz⟩
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ (K : Set (Chart n))
    · exact (s.val.val.val j a).property.1.contDiffAt
        ((C.chart j).open_target.mem_nhds (hk hy))
    refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [K.isCompact.isClosed.isOpen_compl.mem_nhds hy] with z h
    exact hz z h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev FrameL2 (n r : ℕ) := PiLp 2 (fun _ : Fin r ↦ L2Chart n)

def windowL2 : C.testWindow j K →ₗ[ℂ] FrameL2 n r where
  toFun s := WithLp.toLp 2 (fun a ↦ stageBessel K 0 (C.windowComponent j K hk a s))
  map_add' s t := by
    ext a : 1
    exact ((stageBessel K 0).comp (C.windowComponent j K hk a)).map_add s t
  map_smul' c s := by
    ext a : 1
    exact ((stageBessel K 0).comp (C.windowComponent j K hk a)).map_smul c s

theorem windowL2_ae (s : C.testWindow j K) (a : Fin r) :
    (C.windowL2 j K hk s a : Chart n → ℂ) =ᵐ[volume] fun y ↦ C.coordinateValue s.val.val j y a :=
  jet_value (besselCut 0 (stageCut K (C.windowComponent j K hk a s)))

end ANNS.SmoothBundle.CoordinateCover
