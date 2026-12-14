module

public import ANNS.ChapterI.LocalL2Localization
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The square-localized L² norm separates actual measurable section classes

Finite localized coordinates determine the section up to the existing
chartwise a.e. equality. The proof transports null sets on overlaps and uses
the sum-of-squares identity pointwise. Consequently the localization descends
to an injective linear map on the genuine locally-L² quotient.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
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
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (P : SquareSmoothPartition (E := E) (fun j ↦ (C.chart j).source))

theorem aeSectionEq_of_localizedL2_eq {s t : ∀ x,B x}
    (h : ∀ i a,C.localizedL2Function P s i a =ᵐ[μ] C.localizedL2Function P t i a) :
    C.AESectionEq μ s t := by
  intro j
  have hi (i : P.Index) : ∀ᵐ y ∂μ.restrict (C.chart j).target,
      y ∈ (C.mixedTransition C j (P.chart i)).source → ∀ a : Fin r,
        C.localizedL2Function P s i a (C.mixedTransition C j (P.chart i) y)=
          C.localizedL2Function P t i a (C.mixedTransition C j (P.chart i) y) := by
    let e := C.mixedTransition C j (P.chart i)
    have hh : ∀ᵐ y ∂μ.restrict e.target,∀ a : Fin r,
        C.localizedL2Function P s i a y=C.localizedL2Function P t i a y :=
      ae_restrict_of_ae (ae_all_iff.mpr (h i))
    have hp := (C.mixedTransition_quasiMeasurePreserving C μ j (P.chart i)).ae hh
    apply (ae_restrict_iff' e.open_source.measurableSet).mp
    rw [Measure.restrict_restrict e.open_source.measurableSet,
      inter_eq_left.mpr (show e.source ⊆ (C.chart j).target from inter_subset_left)]
    exact hp
  filter_upwards [ae_all_iff.mpr hi,ae_restrict_mem (C.chart j).open_target.measurableSet] with y hy hyt
  let x := (C.chart j).symm y
  change s x=t x
  have hn : ∃ i : P.Index,P.weight i x ≠ 0 := by
    by_contra hn
    have hz : ∀ i : P.Index,P.weight i x=0 := by simpa using hn
    have H := P.sum_sq x
    simp only [hz,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] at H
    exact zero_ne_one H
  obtain ⟨i,hi0⟩ := hn
  have hxi : x ∈ (C.chart (P.chart i)).source := P.subordinate i (subset_tsupport _ hi0)
  let e := C.mixedTransition C j (P.chart i)
  have hye : y ∈ e.source := ⟨hyt,hxi⟩
  have hyi : e y ∈ (C.chart (P.chart i)).target := (e.mapsTo hye).1
  have hinv : (C.chart (P.chart i)).symm (e y)=x := C.mixedTransition_inverse C j (P.chart i) hye
  have hv : (C.trivialization (P.chart i)).linearMapAt ℂ x (s x)=
      (C.trivialization (P.chart i)).linearMapAt ℂ x (t x) := by
    funext a
    have H := hy i hye a
    change C.localizedL2Function P s i a (e y)=C.localizedL2Function P t i a (e y) at H
    simp only [localizedL2Function,indicator_of_mem hyi,localizedL2Raw,sectionCoordinate] at H
    have Hx := (congrArg (fun z : M ↦
      (P.weight i z : ℂ) * (C.trivialization (P.chart i)).linearMapAt ℂ z (s z) a=
        (P.weight i z : ℂ) * (C.trivialization (P.chart i)).linearMapAt ℂ z (t z) a) hinv).mp H
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hi0) Hx
  have H := congrArg ((C.trivialization (P.chart i)).symmₗ ℂ x) hv
  simpa only [(C.trivialization (P.chart i)).symmₗ_linearMapAt (C.source_subset (P.chart i) hxi)] using H

abbrev LocalL2JetSpace := PiLp 2 (fun _ : P.Index × Fin r ↦ Lp ℂ 2 μ)

def localL2JetRepLM : C.localL2Representatives μ →ₗ[ℂ] C.LocalL2JetSpace μ P :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
    (LinearMap.pi fun z : P.Index × Fin r ↦ C.localizedL2RepLM μ P z.1 z.2)

theorem localL2JetRep_eq_iff (s t : C.localL2Representatives μ) :
    C.localL2JetRepLM μ P s=C.localL2JetRepLM μ P t ↔ C.localL2ClassMap μ s=C.localL2ClassMap μ t := by
  constructor
  · intro h
    apply Subtype.ext
    apply (C.measurableClassMk_eq_iff μ s.val t.val).mpr
    apply C.aeSectionEq_of_localizedL2_eq μ P
    intro i a
    have H := congrArg (fun v : C.LocalL2JetSpace μ P ↦ v (i,a)) h
    exact (MemLp.toLp_eq_toLp_iff
      (C.localizedL2_memLp μ P s.val.val (C.localL2Representative_spec μ s) i a)
      (C.localizedL2_memLp μ P t.val.val (C.localL2Representative_spec μ t) i a)).mp H
  · intro h
    apply PiLp.ext
    intro z
    apply (MemLp.toLp_eq_toLp_iff
      (C.localizedL2_memLp μ P s.val.val (C.localL2Representative_spec μ s) z.1 z.2)
      (C.localizedL2_memLp μ P t.val.val (C.localL2Representative_spec μ t) z.1 z.2)).mpr
    exact C.localizedL2Function_congr_ae μ P
      ((C.measurableClassMk_eq_iff μ s.val t.val).mp (congrArg Subtype.val h)) z.1 z.2

def localL2JetLM : C.locallyLpClasses μ 2 →ₗ[ℂ] C.LocalL2JetSpace μ P := by
  have hk : LinearMap.ker (C.localL2ClassMap μ) ≤ LinearMap.ker (C.localL2JetRepLM μ P) := by
    intro s hs
    change C.localL2ClassMap μ s=0 at hs
    change C.localL2JetRepLM μ P s=0
    have h := (C.localL2JetRep_eq_iff μ P s 0).mpr (by simpa only [map_zero] using hs)
    simpa only [map_zero] using h
  let g : {g : C.localL2Representatives μ →ₗ[ℂ] C.LocalL2JetSpace μ P //
      LinearMap.ker (C.localL2ClassMap μ) ≤ LinearMap.ker g} := ⟨C.localL2JetRepLM μ P,hk⟩
  exact (LinearMap.liftOfSurjective (R := ℂ) (M := C.localL2Representatives μ)
    (M₂ := C.locallyLpClasses μ 2) (M₃ := C.LocalL2JetSpace μ P)
    (f := C.localL2ClassMap μ) (C.localL2ClassMap_surjective μ)) g

theorem localL2JetLM_classMap (s : C.localL2Representatives μ) :
    C.localL2JetLM μ P (C.localL2ClassMap μ s)=C.localL2JetRepLM μ P s := by
  simp only [localL2JetLM,LinearMap.equivOfSurjective_apply]

theorem localL2JetLM_injective : Injective (C.localL2JetLM μ P) := by
  intro s t h
  obtain ⟨u,rfl⟩ := C.localL2ClassMap_surjective μ s
  obtain ⟨v,rfl⟩ := C.localL2ClassMap_surjective μ t
  rw [C.localL2JetLM_classMap μ P,C.localL2JetLM_classMap μ P] at h
  exact (C.localL2JetRep_eq_iff μ P u v).mp h

def localL2Norm (s : C.locallyLpClasses μ 2) : ℝ := ‖C.localL2JetLM μ P s‖

theorem localL2Norm_nonneg (s : C.locallyLpClasses μ 2) : 0 ≤ C.localL2Norm μ P s := norm_nonneg _

theorem localL2Norm_eq_zero (s : C.locallyLpClasses μ 2) : C.localL2Norm μ P s=0 ↔ s=0 := by
  change ‖C.localL2JetLM μ P s‖=0 ↔ s=0
  rw [norm_eq_zero]
  constructor
  · intro h
    exact C.localL2JetLM_injective μ P (h.trans (C.localL2JetLM μ P).map_zero.symm)
  · rintro rfl
    exact map_zero _

theorem localL2Norm_add_le (s t : C.locallyLpClasses μ 2) :
    C.localL2Norm μ P (s+t) ≤ C.localL2Norm μ P s+C.localL2Norm μ P t := by
  unfold localL2Norm
  rw [map_add]
  exact norm_add_le _ _

theorem localL2Norm_smul (c : ℂ) (s : C.locallyLpClasses μ 2) :
    C.localL2Norm μ P (c • s)=‖c‖ * C.localL2Norm μ P s := by
  unfold localL2Norm
  rw [map_smul,norm_smul]

end ANNS.SmoothBundle.CoordinateCover
