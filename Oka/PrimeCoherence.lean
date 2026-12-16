module

public import Oka.ChartCoherence

/-! A dense regular patch on a prime analytic germ, avoiding an arbitrary proper analytic subset. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {Z S T : Set V} {a : V} {π : V → B} {f g : V → ℂ}
open HolGerm Weak
variable {t : V → ℂ} {n : ℕ} {c : Fin (n+1) → B → ℂ}

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ B]
variable {d : B → ℂ} {J : B × ℂ → V}

theorem dense_of_cancel (hZ : AnalyticSetAt Z a) (hf : AnalyticAt ℂ f a)
    (hc : ∀ u, germAt f a hf * u ∈ ideal Z a → u ∈ ideal Z a) :
    DenseAlong {z | z ∈ Z ∧ f z ≠ 0} Z a := by
  obtain ⟨m,G,hG,hGe,hgen⟩ := (Restricts.equation (okaII V Z a hZ)
    (fun _ : Unit => f) (fun _ => hf)).generated
  have hv (j) : ∀ᶠ z in 𝓝 a, z ∈ Z → G j () z = 0 := by
    apply (mem_ideal (hG j ())).mp
    apply hc
    apply (mem_ideal (hf.mul (hG j ()))).mpr
    filter_upwards [hGe] with z hz hzs
    simpa [combine] using hz (fun i => if i = j then 1 else 0) hzs
  filter_upwards [Filter.eventually_all.mpr hv,hgen] with q hq hg hqz hh
  have hg' := hg (fun _ _ => 1) (fun _ => analyticAt_const) (by
    filter_upwards [hh] with z hz hs
    have e : f z = 0 := Classical.byContradiction (fun h' => hz ⟨hs,h'⟩)
    simp [e])
  obtain ⟨c,_,he⟩ := hg'
  have e (j) := hq j hqz
  simpa [combine,e] using he.self_of_nhds ()

theorem prime_dense (hZ : AnalyticSetAt Z a) (hp : (ideal Z a).IsPrime)
    (hf : AnalyticAt ℂ f a) (hn : germAt f a hf ∉ ideal Z a) :
    DenseAlong {z | z ∈ Z ∧ f z ≠ 0} Z a :=
  dense_of_cancel hZ hf (fun _ he => (hp.mem_or_mem he).resolve_left hn)

theorem Chart.dense (H : Chart π Z a t c d J) (hp : (ideal Z a).IsPrime) :
    DensePart (patch π Z d) Z a := by
  have hd := H.cover.analytic.comp_of_eq H.dom.hol H.dom.center
  refine ⟨H.smooth,prime_dense H.dom.space hp hd ?_,?_⟩
  · intro he
    have hz := (mem_ideal hd).mp he
    apply H.cover.nz
    filter_upwards [H.dom.onto,H.dom.small hz] with x hx hx' hn
    obtain ⟨z,hz,rfl⟩ := hx
    exact hn (hx' _ ⟨hz,rfl⟩ hz)
  · rw [show Z \ patch π Z d = {z | z ∈ Z ∧ d (π z) = 0} by ext z; simp [patch]]
    exact H.dom.space.cut hd

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ B] in
theorem DensePart.congr (h : DensePart S Z a) (he : ∀ᶠ z in 𝓝 a, z ∈ Z ↔ z ∈ T) :
    DensePart S T a := by
  refine ⟨?_,?_,analytic_congr h.exceptional ?_⟩
  · filter_upwards [h.sub,he.eventually_nhds] with z hz hz' hs using smooth_congr hz' (hz hs)
  · filter_upwards [h.dense,he] with z hz hz' ht using hz (hz'.mpr ht)
  · filter_upwards [he] with z hz using and_congr_left' hz

/-- One holomorphic scalar clears every weak germ at the centre and is
nonvanishing on the chosen dense part. -/
structure Clears (S : Set V) (a : V) (b : V → ℂ) : Prop where
  hol : AnalyticAt ℂ b a
  nz : ∀ᶠ z in 𝓝 a, z ∈ S → b z ≠ 0
  clear : ∀ f, WeakGerm S a f → ∃ u : V → ℂ, AnalyticAt ℂ u a ∧
    ∀ᶠ z in 𝓝 a, z ∈ S → u z = b z * f z

theorem Chart.clears (H : Chart π Z a t c d J) : Clears (patch π Z d) a (Weak.branch c ∘ π) := by
  have ht := H.dom.hol.continuousAt.tendsto
  rw [H.dom.center] at ht
  exact ⟨(Weak.branch_analytic H.cover.coeff).comp_of_eq H.dom.hol H.dom.center,
    (ht.eventually H.cover.sep).mono fun _ hz hs => hz hs.2,fun _ => H.denominator⟩

theorem prime_patch (hZ : AnalyticSetAt Z a) (ha : a ∈ Z) (hp : (ideal Z a).IsPrime)
    (hf : AnalyticAt ℂ f a) (hn : germAt f a hf ∉ ideal Z a) :
    ∃ S, DensePart S Z a ∧ CoherentAt S a ∧ (∃ b, Clears S a b) ∧
      ∀ᶠ z in 𝓝 a, z ∈ S → f z ≠ 0 := by
  obtain ⟨m,π,T,h,he⟩ := parametrization hZ ha
  have hi := ideal_eq he
  rw [hi] at hp hn
  obtain ⟨t,n,c,M⟩ := h.primitive hp
  obtain ⟨r,hr,hre⟩ := h.avoid hp hf hn
  obtain ⟨d,J,H,hde⟩ := M.chart h hr
  refine ⟨_,(H.dense hp).congr (he.mono fun _ e => e.symm),H.coherent,⟨_,H.clears⟩,?_⟩
  have ht := h.hol.continuousAt.tendsto
  rw [h.center] at ht
  filter_upwards [hre,ht.eventually hde] with z hz hh hs using hz hs.1 (hh hs.2)

theorem prime_coherent (hZ : AnalyticSetAt Z a) (ha : a ∈ Z) (hp : (ideal Z a).IsPrime) :
    CoherentAt (smooth Z) a := by
  have hn : germAt (fun _ : V => (1 : ℂ)) a analyticAt_const ∉ ideal Z a :=
    fun h => one_ne_zero ((mem_ideal _).mp h |>.self_of_nhds ha)
  obtain ⟨_,hs,hc,_⟩ := prime_patch hZ ha hp _ hn
  exact hs.transfer hc

end Oka.Third
