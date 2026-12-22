module

public import ANNSUedaBridge.SchroederJetOrder
public import ANNSUedaBridge.SchroederObstruction

/-! # ANNS IV.8.11. Holomorphic representatives of the equation and its obstruction -/

@[expose] public section
noncomputable section
open Set Function Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterIII.Dynamics.Schroeder
namespace ANNS.ChapterIV.Conjugacy

set_option maxHeartbeats 1050000
set_option Elab.async false

variable {n : ℕ} {p q s : Series} {l a b : ℂ} {u : Jet n}
variable {f h g : ℂ → ℂ}

/-- Intrinsic coefficients of an analytic germ. -/
def series (f : ℂ → ℂ) : Series :=
  expansion fun k => iteratedDeriv k f 0 / (k.factorial : ℂ)

theorem has_series (hf : AnalyticAt ℂ f 0) : HasFPowerSeriesAt f (series f) 0 :=
  hf.hasFPowerSeriesAt

theorem series_eq (hf : HasFPowerSeriesAt f p 0) : series f = p :=
  (has_series hf.analyticAt).eq_formalMultilinearSeries hf

theorem series_congr (hf : AnalyticAt ℂ f 0) (he : f =ᶠ[𝓝 0] g) :
    series g = series f :=
  series_eq ((has_series hf).congr he)

/-- Equality of the two sides modulo w^n in the convention of (318). -/
def Solves (f : ℂ → ℂ) (l : ℂ) (h : ℂ → ℂ) (n : ℕ) : Prop :=
  Order n (fun w => f (h w) - h (l*w))

theorem solves_iff (hf : HasFPowerSeriesAt f p 0) (hh : HasFPowerSeriesAt h q 0)
    (hz : h 0 = 0) :
    Solves f l h n ↔ Conjugates p l q n := by
  have hc : HasFPowerSeriesAt (f ∘ h) (p.comp q) 0 :=
    (show HasFPowerSeriesAt f p (h 0) by rwa [hz]).comp hh
  exact (jet_eq_iff hc (scaled hh l)).symm

theorem fixed_of_analytic (hn : 2 ≤ n) (hl : l ≠ 0) (hf : AnalyticAt ℂ f 0)
    (h0 : f 0 = 0) (hd : deriv f 0 = l) (hh : AnalyticAt ℂ h 0)
    (hz : h 0 = 0) (ht : deriv h 0 = 1) (he : Solves f l h n) :
    Fixed (series f) l (jet n (series h)) :=
  fixed_of_representative hn hl ((exponent (has_series hf)).1.trans h0)
    ((exponent (has_series hf)).2.trans hd) ((exponent (has_series hh)).1.trans hz)
    ((exponent (has_series hh)).2.trans ht) ((solves_iff (has_series hf)
      (has_series hh) hz).mp he)

/-- Every analytic lift is represented to degree n by the polynomial
with the prescribed lower coefficients and its own nth coefficient. -/
theorem lift_representative (hh : HasFPowerSeriesAt h q 0) (e : jet n q = u) :
    Order (n+1) (fun z => h z - corrected u (q.coeff n) z) :=
  (jet_eq_iff hh (corrected_expansion _ _)).mp (jet_succ_eq_lift e)

/-- Discrepancy coefficient of any analytic lift. -/
def coefficient (f : ℂ → ℂ) (l : ℂ) (h : ℂ → ℂ) (n : ℕ) :=
  (series (fun w => f (h w) - h (l*w))).coeff n

theorem coefficient_eq (hf : HasFPowerSeriesAt f p 0)
    (hh : HasFPowerSeriesAt h q 0) (hz : h 0 = 0) (l : ℂ) (n : ℕ) :
    coefficient f l h n = defect p l q n := by
  have hc : HasFPowerSeriesAt (f ∘ h) (p.comp q) 0 :=
    (show HasFPowerSeriesAt f p (h 0) by rwa [hz]).comp hh
  change (series ((f ∘ h) - (fun w => h (l*w)))).coeff n = _
  rw [series_eq (hc.sub (scaled hh l))]
  rfl

theorem equation_318 (hf : HasFPowerSeriesAt f p 0) (hh : HasFPowerSeriesAt h q 0)
    (hz : h 0 = 0) (v : Conjugates p l q n) :
    Order (n+1) (fun w => f (h w) - h (l*w) - defect p l q n * w^n) := by
  have hc : HasFPowerSeriesAt (f ∘ h) (p.comp q) 0 :=
    (show HasFPowerSeriesAt f p (h 0) by rwa [hz]).comp hh
  exact leading (hc.sub (scaled hh l)) (conjugates_iff.mp v)

/-- The unique coefficient characterized by the Big O expansion. -/
theorem coefficient_iff (hf : AnalyticAt ℂ f 0) (hh : AnalyticAt ℂ h 0)
    (hz : h 0 = 0) (he : Solves f l h n) :
    Order (n+1) (fun w => f (h w) - h (l*w) - a*w^n) ↔ a = coefficient f l h n := by
  have H := equation_318 (has_series hf) (has_series hh) hz
    ((solves_iff (has_series hf) (has_series hh) hz).mp he)
  rw [coefficient_eq (has_series hf) (has_series hh) hz]
  exact ⟨fun t => leading_unique (f := fun w => f (h w) - h (l*w)) t H, fun e => e.symm ▸ H⟩

end ANNS.ChapterIV.Conjugacy
