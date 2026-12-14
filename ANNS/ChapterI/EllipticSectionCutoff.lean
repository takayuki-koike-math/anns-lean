module

public import ANNS.ChapterI.EllipticTestOn
public import ANNS.ChapterI.BundleSmoothMultiplication
public import ANNS.ChapterI.CompactSchwartzCutoffs

/-! # Compact cutoffs and multiplication in the section test space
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
variable [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]

theorem compact_cutoff {K U : Set M} (hK : IsCompact K) (ho : IsOpen U) (hk : K ⊆ U) :
    ∃ a : M → ℝ,ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ) ∞ a ∧ HasCompactSupport a ∧ tsupport a ⊆ U ∧
      K ⊆ interior {x | a x = 1} ∧ ∀ x,a x ∈ Icc 0 1 := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Chart n) M
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hK ho hk
  obtain ⟨a,h1,h0,ha⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ,Fin n → ℝ) hK.isClosed hKL (n := ⊤)
  have hs : tsupport a ⊆ L := closure_minimal
    (fun x hx ↦ Classical.byContradiction fun h ↦ hx (h0 x h)) hL.isClosed
  exact ⟨a,a.contMDiff,hL.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans hLU,
    subset_interior_iff_mem_nhdsSet.mpr h1,ha⟩

variable {a : M → ℝ} (ha : ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ) ∞ a)

def realCut : C.compatible →L[ℂ] C.compatible :=
  C.smoothMultiply (fun x ↦ (a x : ℂ)) (Complex.ofRealCLM.contMDiff.comp ha)

omit [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] in
theorem realCut_glue (s : C.compatible) (x : M) :
    C.glue (C.realCut ha s) x = (a x : ℂ) • C.glue s x :=
  C.smoothMultiply_glue _ _ _ _

omit [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] in
theorem realCut_test {U : Set M} (hc : HasCompactSupport a) (ht : tsupport a ⊆ U)
    (s : C.compatible) : C.TestOn U (C.realCut ha s) := by
  refine ⟨tsupport a,hc,ht,?_⟩
  intro x hx
  change C.glue (C.realCut ha s) x = 0
  rw [C.realCut_glue,image_eq_zero_of_notMem_tsupport hx,Complex.ofReal_zero,zero_smul]

end ANNS.SmoothBundle.CoordinateCover
