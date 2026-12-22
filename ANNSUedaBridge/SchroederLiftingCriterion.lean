module

public import ANNSUedaBridge.SchroederJetCompatible

/-! # ANNS IV.8.11. An entry point using only germs, orders of vanishing and the coefficient in (318) -/

@[expose] public section
noncomputable section
open Set Function Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterIII.Dynamics.Schroeder
namespace ANNS.ChapterIV.Conjugacy

set_option maxHeartbeats 1050000
set_option Elab.async false

variable {n : ℕ} {f h g : ℂ → ℂ} {l r b : ℂ}

/-- An analytic representative with the same terms as h below degree n. -/
def LiftOf (n : ℕ) (h g : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ g 0 ∧ Order n (fun z => g z - h z)

theorem liftOf_iff (hh : AnalyticAt ℂ h 0) :
    LiftOf n h g ↔ Represents (jet n (series h)) g := by
  have e (hg : AnalyticAt ℂ g 0) :
      Order n (fun z => g z - h z) ↔ Represents (jet n (series h)) g :=
    (jet_eq_iff (has_series hg) (has_series hh)).symm.trans
      (represents_iff (has_series hg)).symm
  exact ⟨fun x => (e x.1).mp x.2, fun x => ⟨x.1, (e x.1).mpr x⟩⟩

theorem lift_self (n : ℕ) (hh : AnalyticAt ℂ h 0) : LiftOf n h h :=
  (liftOf_iff hh).mpr ((represents_iff (has_series hh)).mpr rfl)

/-- Formula (318) may be given using any lift h. The coefficient of a
further lift g is computed relative to it, modulo order n+1. -/
theorem change_of_representative (hn : 2 ≤ n) (hl : l ≠ 0)
    (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) (hd : deriv f 0 = l)
    (hh : AnalyticAt ℂ h 0) (hz : h 0 = 0) (ht : deriv h 0 = 1)
    (hr : Leading (f ∘ h) (fun z => h (l*z)) n r)
    (hg : AnalyticAt ℂ g 0) (hb : Leading g h n b) :
    Leading (f ∘ g) (fun z => g (l*z)) n (r - (l^n-l) * b) := by
  have e : Solves f l h n := hr.below
  have v := fixed_of_analytic hn hl hf h0 hd hh hz ht e
  have w := (liftOf_iff hh).mp (lift_self n hh)
  have t := (liftOf_iff hh).mp (show LiftOf n h g from ⟨hg,hb.below⟩)
  apply (coefficient_iff hf hg (v.tangent t).1 (v.solves_below hf t)).mpr
  rw [(coefficient_iff hf hh hz e).mp hr, v.coefficient_change hf w,
    v.coefficient_change hf t, ← ((leading_iff (has_series hg) (has_series hh)).mp hb).2]
  ring

/-- Proposition IV.8.11 with no choice of coordinates on the space of jets.
The given h is any holomorphic representative. The equation in the hypothesis
is exactly (318), and the differences on the last line range over all lifts. -/
theorem proposition_8_11_germ (hn : 2 ≤ n) (hl : l ≠ 0)
    (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) (hd : deriv f 0 = l)
    (hh : AnalyticAt ℂ h 0) (hz : h 0 = 0) (ht : deriv h 0 = 1)
    (hr : Order (n+1) (fun z => f (h z) - h (l*z) - r*z^n)) :
    (∀ g, LiftOf n h g → Obs f l g n = obstruction l n r) ∧
    (obstruction l n r = 0 ↔ ∃ g, LiftOf n h g ∧ Solves f l g (n+1)) ∧
    (∀ a, LiftOf n h a → Solves f l a (n+1) →
      (fun g : ℂ → ℂ => (series g).coeff n - (series a).coeff n) ''
        {g | LiftOf n h g ∧ Solves f l g (n+1)} = ↑(LinearMap.ker (delta l n))) := by
  have e : Solves f l h n :=
    (show Leading (f ∘ h) (fun z => h (l*z)) n r from hr).below
  have v := fixed_of_analytic hn hl hf h0 hd hh hz ht e
  have w := (liftOf_iff hh).mp (lift_self n hh)
  rw [(coefficient_iff hf hh hz e).mp hr]
  simp only [liftOf_iff hh]
  exact ⟨fun _ t => (v.obs_lift hf t).trans (v.obs_lift hf w).symm, v.obs_iff hf w,
    fun _ => v.differences_of_lifts hf⟩

end ANNS.ChapterIV.Conjugacy
