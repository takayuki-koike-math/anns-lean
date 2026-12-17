module

public import ANNS.ChapterIII.HartogsProduct
public import ANNS.ChapterIII.HartogsCoordinate

/-! # ANNS III.1.18, III.1.20, III.1.22. Hartogs' theorem in arbitrary finite dimension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace ANNS.ChapterIII.Hartogs

open Filter Set Metric
open scoped Topology NNReal Classical

variable {n : ℕ} {D : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → ℂ}

theorem Separate.analytic (h : Separate D f) (hD : IsOpen D) :
    AnalyticOnNhd ℂ f D := by
  induction n with
  | zero =>
    intro x _
    exact (show AnalyticAt ℂ (fun _ ↦ f x) x from analyticAt_const).congr
      (Eventually.of_forall fun y ↦ congrArg f (Subsingleton.elim x y))
  | succ n ih =>
    let L := assemble n
    have h1 (p : (Fin n → ℂ) × ℂ) (hp : p ∈ L ⁻¹' D) :
        DifferentiableAt ℂ (fun z ↦ f (L (z,p.2))) p.1 := by
      have ho : IsOpen {z | assemble n (z,p.2) ∈ D} :=
        hD.preimage (L.continuous.comp (continuous_id.prodMk continuous_const))
      exact (ih (h.tail p.2) ho p.1 hp).differentiableAt
    have h2 (p : (Fin n → ℂ) × ℂ) (hp : p ∈ L ⁻¹' D) :
        DifferentiableAt ℂ (fun w ↦ f (L (p.1,w))) p.2 := h.head hp
    have ha := product (F := f ∘ L) (hD.preimage L.continuous) h1 h2
    intro x hx
    have hm : L.symm x ∈ L ⁻¹' D := by simpa only [mem_preimage,L.apply_symm_apply] using hx
    simpa only [Function.comp_def,L.apply_symm_apply] using
      (ha _ hm).comp (L.symm.analyticAt x)

theorem of_analytic {ι : Type} [Fintype ι] [DecidableEq ι] {D : Set (ι → ℂ)}
    {f : (ι → ℂ) → ℂ} (ha : AnalyticOnNhd ℂ f D) : Separate D f := by
  intro x hx i
  let v : ι → ℂ := Pi.single i 1
  have hp : AnalyticAt ℂ (fun t : ℂ ↦ x + t • v) 0 :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have he : (fun t : ℂ ↦ x + Pi.single i t) = fun t : ℂ ↦ x + t • v := by
    funext t
    ext j
    by_cases h : j = i <;> simp [v,h]
  exact ((ha x hx).comp_of_eq (f := fun t : ℂ ↦ x + Pi.single i t)
    (he.symm ▸ hp) (by simp)).differentiableAt

theorem separate_iff_analytic (hD : IsOpen D) :
    Separate D f ↔ AnalyticOnNhd ℂ f D := ⟨fun h ↦ h.analytic hD,of_analytic⟩

theorem separate_iff_differentiable (hD : IsOpen D) :
    Separate D f ↔ DifferentiableOn ℂ f D :=
  ⟨fun h ↦ (h.analytic hD).differentiableOn,
    fun h ↦ of_analytic (Oka.Cauchy.analyticOnNhd_of_differentiableOn hD h)⟩

end ANNS.ChapterIII.Hartogs
