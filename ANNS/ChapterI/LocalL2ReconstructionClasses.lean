module

public import ANNS.ChapterI.LocalL2ReconstructionFunction

/-! # Reconstruction on the actual locally L² section quotient

Coordinate a.e. equalities are transported through genuine smooth chart
changes. The reconstruction is already a left inverse of localization;
boundedness and Hilbert completeness are established in subsequent files.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B)
    (P : SquareSmoothPartition (E := E) (fun j ↦ (C.chart j).source))
    (μ : Measure E) [μ.IsAddHaarMeasure]

theorem reconstructLocalFunctions_congr_ae {f g : P.Index → Fin r → E → ℂ}
    (h : ∀ i a,f i a =ᵐ[μ] g i a) :
    C.AESectionEq μ (C.reconstructLocalFunctions P f) (C.reconstructLocalFunctions P g) := by
  intro j
  have hi (i : P.Index) : ∀ᵐ y ∂μ.restrict (C.chart j).target,
      y ∈ (C.mixedTransition C j (P.chart i)).source → ∀ a : Fin r,
        f i a (C.mixedTransition C j (P.chart i) y)=g i a (C.mixedTransition C j (P.chart i) y) := by
    let e := C.mixedTransition C j (P.chart i)
    have hh : ∀ᵐ y ∂μ.restrict e.target,∀ a : Fin r,f i a y=g i a y :=
      ae_restrict_of_ae (ae_all_iff.mpr (h i))
    have hp := (C.mixedTransition_quasiMeasurePreserving C μ j (P.chart i)).ae hh
    apply (ae_restrict_iff' e.open_source.measurableSet).mp
    rw [Measure.restrict_restrict e.open_source.measurableSet,
      inter_eq_left.mpr (show e.source ⊆ (C.chart j).target from inter_subset_left)]
    exact hp
  filter_upwards [ae_all_iff.mpr hi,ae_restrict_mem (C.chart j).open_target.measurableSet] with y hy hyt
  let x := (C.chart j).symm y
  change (∑ i,C.weightedLocalLift P i (f i)) x=(∑ i,C.weightedLocalLift P i (g i)) x
  rw [Finset.sum_apply,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hx : x ∈ (C.chart (P.chart i)).source
  · have hv : (fun a ↦ f i a (C.chart (P.chart i) x))=(fun a ↦ g i a (C.chart (P.chart i) x)) :=
      funext (hy i ⟨hyt,hx⟩)
    simp only [weightedLocalLift,hv]
  · have hn : x ∉ tsupport (P.weight i) := fun h ↦ hx (P.subordinate i h)
    rw [C.weightedLocalLift_zero P i (f i) hn,C.weightedLocalLift_zero P i (g i) hn]

def reconstructLocalL2Representative (v : C.LocalL2JetSpace μ P) : C.localL2Representatives μ := by
  let s := C.reconstructLocalFunctions P (fun i a ↦ (v (i,a) : E → ℂ))
  have hs : C.LocallyLpSection μ 2 s :=
    C.reconstructLocalFunctions_locallyL2 P μ _ (fun i a ↦ Lp.memLp (v (i,a)))
  exact ⟨⟨s,C.locallyLpSection_measurable μ 2 hs⟩,(C.measurableClassMk_mem_locallyLp_iff μ 2 _).mpr hs⟩

def reconstructLocalL2 (v : C.LocalL2JetSpace μ P) : C.locallyLpClasses μ 2 :=
  C.localL2ClassMap μ (C.reconstructLocalL2Representative P μ v)

theorem reconstructLocalL2_localize (s : C.locallyLpClasses μ 2) :
    C.reconstructLocalL2 P μ (C.localL2JetLM μ P s)=s := by
  obtain ⟨s,rfl⟩ := C.localL2ClassMap_surjective μ s
  rw [C.localL2JetLM_classMap μ P]
  apply Subtype.ext
  apply (C.measurableClassMk_eq_iff μ _ _).mpr
  change C.AESectionEq μ
    (C.reconstructLocalFunctions P (fun i a ↦ (C.localL2JetRepLM μ P s (i,a) : E → ℂ))) s.val.val
  have h := C.reconstructLocalFunctions_congr_ae P μ
    (fun i a ↦ C.localizedL2RepLM_ae μ P s i a)
  rw [C.reconstruct_localized P] at h
  exact h

theorem reconstructLocalL2_surjective : Surjective (C.reconstructLocalL2 P μ) :=
  fun s ↦ ⟨C.localL2JetLM μ P s,C.reconstructLocalL2_localize P μ s⟩

end ANNS.SmoothBundle.CoordinateCover
