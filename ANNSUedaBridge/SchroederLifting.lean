module

public import ANNSUedaBridge.SchroederJetAnalytic

/-! # ANNS IV.8.11. Analytic lifts of a prescribed jet and the solution space -/

@[expose] public section
noncomputable section
open Set Function Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterIII.Dynamics.Schroeder
namespace ANNS.ChapterIV.Conjugacy

set_option maxHeartbeats 1050000
set_option Elab.async false

variable {n : ℕ} {p q : Series} {l a b : ℂ} {u : Jet n} {f h g : ℂ → ℂ}

/-- The germ h realizes the jet u, with no restriction on the next coefficient. -/
def Represents (u : Jet n) (h : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ h 0 ∧ Order n (fun z => h z - polynomial u z)

theorem Represents.jet_eq (w : Represents u h) : jet n (series h) = u :=
  ((jet_eq_iff (has_series w.1) (polynomial_expansion u)).mpr w.2).trans (jet_lift _ _)

theorem represents_iff (hh : HasFPowerSeriesAt h q 0) :
    Represents u h ↔ jet n q = u := by
  rw [Represents, ← jet_eq_iff hh (polynomial_expansion u), jet_lift]
  exact and_iff_right hh.analyticAt

theorem represents_corrected (u : Jet n) (b : ℂ) : Represents u (corrected u b) :=
  (represents_iff (corrected_expansion u b)).mpr (jet_lift _ _)

theorem represents_polynomial (u : Jet n) : Represents u (polynomial u) :=
  (represents_iff (polynomial_expansion u)).mpr (jet_lift _ _)

theorem Represents.unique_next (w : Represents u h) :
    ∃! b : ℂ, Order (n+1) (fun z => h z - corrected u b z) := by
  refine ⟨(series h).coeff n, lift_representative (has_series w.1) w.jet_eq, ?_⟩
  intro b hb
  have e := (jet_eq_iff (has_series w.1) (corrected_expansion u b)).mpr hb
  have r := (jet_succ_eq_iff w.jet_eq (jet_lift u b)).mp e
  exact (r.trans (lift_at u b)).symm

namespace Fixed
variable (v : Fixed (series f) l u)
include v

theorem tangent (w : Represents u h) : h 0 = 0 ∧ deriv h 0 = 1 :=
  ⟨(exponent (has_series w.1)).1.symm.trans (v.normalized w.jet_eq).1,
   (exponent (has_series w.1)).2.symm.trans (v.normalized w.jet_eq).2⟩

theorem solves_below (hf : AnalyticAt ℂ f 0) (w : Represents u h) :
    Solves f l h n :=
  (solves_iff (has_series hf) (has_series w.1) (v.tangent w).1).mpr (v.lower w.jet_eq)

theorem coefficient_change (hf : AnalyticAt ℂ f 0) (w : Represents u h) :
    coefficient f l h n = remainder (series f) u - (l^n - l) * (series h).coeff n := by
  rw [coefficient_eq (has_series hf) (has_series w.1) (v.tangent w).1, v.change w.jet_eq]

theorem represents_318 (hf : AnalyticAt ℂ f 0) :
    Order (n+1) (fun z => f (polynomial u z) - polynomial u (l*z) -
      remainder (series f) u * z^n) := by
  have e := equation_318 (has_series hf) (polynomial_expansion u)
    (v.tangent (represents_polynomial u)).1 v.agrees
  rwa [v.canonical] at e

theorem change_318 (hf : AnalyticAt ℂ f 0) (b : ℂ) :
    Order (n+1) (fun z => f (corrected u b z) - corrected u b (l*z) -
      (remainder (series f) u - (l^n - l) * b) * z^n) := by
  have e := equation_318 (has_series hf) (corrected_expansion u b)
    (v.tangent (represents_corrected u b)).1 (v.lower (jet_lift _ _))
  rwa [v.change (jet_lift _ _), lift_at] at e

theorem extension_iff (hf : AnalyticAt ℂ f 0) (w : Represents u h) :
    Solves f l h (n+1) ↔ (l^n - l) * (series h).coeff n = remainder (series f) u :=
  (solves_iff (has_series hf) (has_series w.1) (v.tangent w).1).trans (v.lift_iff w.jet_eq)

theorem equation_319 (hf : AnalyticAt ℂ f 0) :
    Solves f l (corrected u b) (n+1) ↔ (l^n - l) * b = remainder (series f) u := by
  rw [v.extension_iff hf (represents_corrected u b), series_eq (corrected_expansion u b),
    lift_at]

theorem vanishes (hf : AnalyticAt ℂ f 0) :
    obs (series f) l u = 0 ↔ ∃ g, Represents u g ∧ Solves f l g (n+1) := by
  rw [v.zero_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨b,hb⟩
    exact ⟨corrected u b, represents_corrected u b, (v.equation_319 hf).mpr (v.equation.mp hb)⟩
  · rintro ⟨g,w,hg⟩
    exact ⟨(series g).coeff n, v.equation.mpr ((v.extension_iff hf w).mp hg)⟩

theorem differences_analytic (hf : AnalyticAt ℂ f 0)
    (ha : Solves f l (corrected u a) (n+1)) :
    (fun b => b - a) '' {b | Solves f l (corrected u b) (n+1)} =
      ↑(LinearMap.ker (delta l n)) := by
  have e (b : ℂ) : Solves f l (corrected u b) (n+1) ↔ ExtendsBy (series f) l u b :=
    (v.equation_319 hf).trans v.equation.symm
  rw [show {b | Solves f l (corrected u b) (n+1)} =
    {b | ExtendsBy (series f) l u b} from Set.ext e]
  exact v.differences ((e a).mp ha)

end Fixed

end ANNS.ChapterIV.Conjugacy
