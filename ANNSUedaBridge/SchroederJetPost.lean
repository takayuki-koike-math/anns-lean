module

public import ANNSUedaBridge.SchroederJetLeading

/-! # ANNS IV.8.11. Postcomposition and inversion of leading differences -/

@[expose] public section
noncomputable section
open Set Function Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterIII.Dynamics.Schroeder
namespace ANNS.ChapterIV.Conjugacy

set_option maxHeartbeats 1050000
set_option Elab.async false

variable {n : ℕ} {f g h F G : ℂ → ℂ} {a b : ℂ} {p q r : Series}

theorem leading_iff (hf : HasFPowerSeriesAt f p 0) (hg : HasFPowerSeriesAt g q 0) :
    Leading f g n a ↔ jet n p = jet n q ∧ p.coeff n - q.coeff n = a := by
  have aux (he : jet n p = jet n q) :
      Leading f g n (p.coeff n - q.coeff n) := by
    have t : ∀ i < n, (p-q).coeff i = 0 := fun i hi =>
      sub_eq_zero.mpr (congrFun he ⟨i,hi⟩)
    exact leading (hf.sub hg) t
  constructor
  · intro v
    have e := (jet_eq_iff hf hg).mpr v.below
    exact ⟨e,leading_unique (f := fun z => f z - g z) (aux e) v⟩
  · rintro ⟨e,rfl⟩
    exact aux e

theorem post_jet (e : jet n p = jet n q) (r : Series) :
    jet n (r.comp p) = jet n (r.comp q) := by
  have h : ∀ i < n, p.coeff i = q.coeff i := fun i hi => congrFun e ⟨i,hi⟩
  funext i
  change (r.comp p).coeff i.val = (r.comp q).coeff i.val
  rcases Nat.eq_zero_or_pos i.val with t|t
  · rw [t,comp_zero,comp_zero]
  · rw [composition _ _ t, composition _ _ t, h _ i.isLt,
      depends_on_earlier r.coeff (n := i.val) (fun j hj => h j (lt_trans hj i.isLt))]

theorem Leading.post (v : Leading f g n a) (hn : 0 < n)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (fz : f 0 = 0) (gz : g 0 = 0)
    (hh : AnalyticAt ℂ h 0) :
    Leading (h ∘ f) (h ∘ g) n (deriv h 0 * a) := by
  have pf := has_series hf
  have pg := has_series hg
  have ph := has_series hh
  have u := (show HasFPowerSeriesAt h (series h) (f 0) by rwa [fz]).comp pf
  have w := (show HasFPowerSeriesAt h (series h) (g 0) by rwa [gz]).comp pg
  obtain ⟨e,d⟩ := (leading_iff pf pg).mp v
  refine (leading_iff u w).mpr ⟨post_jet e _, ?_⟩
  rw [composition _ _ hn,composition _ _ hn,(exponent ph).2,
    depends_on_earlier (series h).coeff (b := (series f).coeff) (c := (series g).coeff)
      (n := n) (fun j hj => congrFun e ⟨j,hj⟩), ← d]
  ring

theorem Leading.post_one (v : Leading f g n a) (hn : 0 < n)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (fz : f 0 = 0) (gz : g 0 = 0)
    (hh : AnalyticAt ℂ h 0) (hd : deriv h 0 = 1) : Leading (h ∘ f) (h ∘ g) n a := by
  simpa only [hd,one_mul] using v.post hn hf hg fz gz hh

theorem Leading.reverse (v : Leading f g n a) : Leading g f n (-a) := by
  apply (Order.scale v (-1)).same
  filter_upwards with z
  ring

/-- Both equations hold as germs, without requiring either representative
to be defined as an inverse on a fixed global set. -/
structure InverseAt (h g : ℂ → ℂ) : Prop where
  regular : AnalyticAt ℂ g 0
  zero : g 0 = 0
  tangent : deriv g 0 = 1
  left : ∀ᶠ w in 𝓝 (0 : ℂ), g (h w) = w
  right : ∀ᶠ w in 𝓝 (0 : ℂ), h (g w) = w

theorem inverse_at (hh : AnalyticAt ℂ h 0) (hz : h 0 = 0) (ht : deriv h 0 = 1) :
    ∃ g, InverseAt h g := by
  obtain ⟨u,rfl⟩ := Suspension.Germ.represents hh hz (ht.trans_ne one_ne_zero)
  refine ⟨u.e.symm,u.inverse _ u.target,u.symm_zero,?_,?_,?_⟩
  · rw [Suspension.Koenigs.inverse_derivative, Suspension.Germ.multiplier,ht,inv_one]
  · exact (u.e.open_source.eventually_mem u.zero).mono (fun _ hx => u.e.left_inv hx)
  · exact (u.e.open_target.eventually_mem u.target).mono (fun _ hx => u.e.right_inv hx)

/-- Inversion of tangent germs changes the first difference by a minus sign. -/
theorem Leading.inverse (v : Leading f g n a) (hn : 0 < n)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (fz : f 0 = 0) (gz : g 0 = 0)
    (u : InverseAt f F) (w : InverseAt g G) : Leading F G n (-a) := by
  have t := (v.post_one hn hf hg fz gz u.regular u.tangent).pre_one
    w.regular w.zero w.tangent
  have ev : Tendsto G (𝓝 0) (𝓝 0) := by
    simpa only [w.zero] using w.regular.continuousAt.tendsto
  apply t.reverse.congr
  · filter_upwards [w.right] with z hz
    simp only [comp_apply,hz]
  · exact ev.eventually u.left

end ANNS.ChapterIV.Conjugacy
