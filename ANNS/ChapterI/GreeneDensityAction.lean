module

public import ANNS.ChapterI.GreeneDensitySymbol

/-! # Local germs and unique continuation of real divergence equations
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

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

variable {n : ℕ} {U K : Set (Chart n)} {x : Chart n}
    {f g : Chart n → ℝ} {F G : Chart n → ℂ}

namespace Divergence
variable {P : Divergence n}

theorem divergence_congr (P : Divergence n) (ho : IsOpen U) (h : EqOn F G U) :
    EqOn (P.divergenceForm F) (P.divergenceForm G) U := by
  intro x hx
  unfold divergenceForm
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    diff_congr ho (fun y hy ↦ congrArg ((P.coeff i j y : ℂ) * ·)
      (diff_congr ho h [j] hy)) [i] hx

theorem Model.mono (B : Model P U) (hs : K ⊆ U) : Nonempty (Model P K) :=
  ⟨⟨B.A,fun z i j ↦ (B.smooth z i j).mono hs,fun F hf ↦ (B.action F hf).mono hs,
    fun _ hy ↦ B.principal _ (hs hy)⟩⟩

theorem Model.run (B : Model P U) (ho : IsOpen K) (hs : K ⊆ U)
    (hF : ContDiffOn ℝ ∞ F K) (i : Fin 1) :
    EqOn (runSystem B.A (fun _ ↦ F) i) (P.divergenceForm F) K := by
  intro y hy
  obtain ⟨V,hV,hv,_,L,he,hl⟩ := smooth_window_extension ho (singleton_subset_iff.mpr hy)
    isCompact_singleton
  have hy' := hv (mem_singleton y)
  have hi : i = 0 := Subsingleton.elim _ _
  rw [run_entries,Fin.sum_univ_one,hi,← P.divergence_congr hV (he F).symm hy',
    ← B.action _ (hl F hF) (hs hy)]
  exact Finset.sum_congr rfl fun z _ ↦ congrArg (B.A z y 0 0 * ·)
    (diff_congr hV (he F) (SmoothPartials.canonicalWord z.2) hy')

theorem Model.real (B : Model P U) (h : P.Good U) (ho : IsOpen K) (hs : K ⊆ U)
    (hf : ContDiffOn ℝ ∞ f K) (i : Fin 1) (hx : x ∈ K) :
    runSystem B.A (fun _ y ↦ (f y : ℂ)) i x = ((P.ρ x * P.delta f x : ℝ) : ℂ) :=
  (B.run ho hs (Complex.ofRealCLM.contDiff.comp_contDiffOn hf) i hx).trans
    ((h.mono hs).form_eq ho hf hx)

theorem Model.zero_iff (B : Model P U) (h : P.Good U) (ho : IsOpen K) (hs : K ⊆ U)
    (hf : ContDiffOn ℝ ∞ f K) :
    (∀ i,EqOn (runSystem B.A (fun _ y ↦ (f y : ℂ)) i) 0 K) ↔ EqOn (P.delta f) 0 K := by
  constructor
  · intro H y hy
    have hy' := H 0 hy
    simpa [B.real h ho hs hf 0 hy,(h.positive y (hs hy)).ne'] using hy'
  · intro H i y hy
    simp [B.real h ho hs hf i hy,H hy]

theorem Good.propagates (h : P.Good U) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hz : EqOn (P.delta f) 0 U) : UniqueContinuation.Propagates f U := by
  obtain ⟨B⟩ := h.model_exists ho
  let F : Chart n → EllipticLocal.Fiber 1 := fun y _ ↦ (f y : ℂ)
  have hc : ContDiffOn ℝ ∞ F U := contDiffOn_pi.mpr (fun _ ↦
    Complex.ofRealCLM.contDiff.comp_contDiffOn hf)
  have he : ∀ y ∈ U,applyOperator B.A F y = 0 :=
    fun _ hy ↦ funext fun i ↦ (B.zero_iff h ho Subset.rfl hf).mpr hz i hy
  intro y hy
  obtain ⟨r,hr,hs,hp⟩ := ScalarPrincipal.propagates ho B.smooth (fun _ ↦ B.negative h)
    hc he y hy
  refine ⟨r,hr,hs,fun z hz' hg w hw ↦ ?_⟩
  have he' : F =ᶠ[𝓝 z] 0 := by
    filter_upwards [hg] with v hv
    ext i
    simp [F,hv]
  simpa [F] using congrFun (hp z hz' he' hw) 0

end Divergence

end ANNS.GreeneWu
