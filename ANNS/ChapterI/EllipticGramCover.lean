module

public import ANNS.ChapterI.EllipticGramActive
public import ANNS.ChapterI.EllipticGramParent

/-! # One neighborhood for all contributions to the partition metric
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
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))

    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : C.SobolevSpace P 0 ≃L[ℂ] H)

variable {K U : Set (Chart n)} {G : P.Index → Chart n → Block r}

variable [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]

theorem gram_piece (h : C.GramFormula P e G)
    (i : P.Index) {x : Chart n} (hx : x ∈ C.weightWindow P i) (j : P.Index) :
    ∃ U : Set (Chart n),IsOpen U ∧ x ∈ U ∧
      ∃ D,C.Contribution P i j (G j) U D := by
  by_cases hij : i = j
  · subst j
    exact ⟨_,C.weightWindow_open P i,hx,_,C.gram_parent P e h i⟩
  by_cases hj : (C.chart (P.chart i)).symm x ∈ (C.chart (P.chart j)).source
  · exact ⟨_,(C.mixedTransition C (P.chart i) (P.chart j)).open_source,⟨hx.1,hj⟩,_,
      C.gram_active P e h i j hij⟩
  let V := (C.chart (P.chart i)).target ∩
    (C.chart (P.chart i)).symm ⁻¹' (tsupport (P.weight j))ᶜ
  have hv : IsOpen V :=
    (C.chart _).isOpen_inter_preimage_symm (isClosed_tsupport _).isOpen_compl
  exact ⟨V,hv,⟨hx.1,fun ht ↦ hj (P.subordinate j ht)⟩,_,
    C.gram_inactive P i j _ hij (fun _ hy ↦ hy.2)⟩

theorem gram_neighborhood (h : C.GramFormula P e G)
    (i : P.Index) {x : Chart n} (hx : x ∈ C.weightWindow P i) :
    ∃ U : Set (Chart n),IsOpen U ∧ x ∈ U ∧ U ⊆ C.weightWindow P i ∧
      ∃ D : P.Index → Chart n → Block r,∀ j,C.Contribution P i j (G j) U (D j) := by
  choose V ho hv D hd using C.gram_piece P e h i hx
  let U := C.weightWindow P i ∩ ⋂ j,V j
  refine ⟨U,(C.weightWindow_open P i).inter (isOpen_iInter_of_finite ho),
    ⟨hx,mem_iInter.mpr hv⟩,inter_subset_left,D,?_⟩
  intro j
  have hu : U ⊆ V j := fun _ hy ↦ mem_iInter.mp hy.2 j
  exact ⟨fun a b ↦ ((hd j).smooth a b).mono hu,
    fun y hy ↦ (hd j).nonneg y (hu hy),fun h' y hy ↦ (hd j).strict h' y (hu hy),
    fun K hk ↦ (hd j).integral K (hk.trans hu)⟩

end ANNS.SmoothBundle.CoordinateCover
