module

public import Oka.ThirdInduction

/-! Non-zero-divisors, dense complements and a single uniform denominator on a general analytic set. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {S T Z : Set V} {p : V} {f g : V → ℂ}
variable {d : V → ℂ}

omit [FiniteDimensional ℂ V] in
theorem nz_of_dense (h : DenseAlong S Z p) (hd : AnalyticAt ℂ d p)
    (hn : ∀ᶠ z in 𝓝 p, z ∈ S → d z ≠ 0)
    (hs : ∀ᶠ z in 𝓝 p, z ∈ S → z ∈ Z) :
    residue Z p (germAt d p hd) ∈ nonZeroDivisors (LocalRing Z p) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro u hu
  obtain ⟨b,hb,rfl⟩ := residue_surj u
  rw [← map_mul] at hu
  have he := (residue_zero (Z := Z) (hb.mul hd)).mp hu
  apply (residue_zero hb).mpr
  filter_upwards [h,hb.eventually_analyticAt,he.eventually_nhds,hs.eventually_nhds,
    hn.eventually_nhds] with z hz hzb hze hzs hzn hz'
  apply dense_value (g := fun _ => 0) (hz hz') hzb.continuousAt continuousAt_const
  filter_upwards [hze,hzs,hzn] with x hx hx' hne hxs
  exact (mul_eq_zero.mp (hx (hx' hxs))).resolve_right (hne hxs)

theorem dense_of_nz (hZ : AnalyticSetAt Z p) (hd : AnalyticAt ℂ d p)
    (hn : residue Z p (germAt d p hd) ∈ nonZeroDivisors (LocalRing Z p)) :
    DenseAlong {z | z ∈ Z ∧ d z ≠ 0} Z p := by
  apply dense_of_cancel hZ hd
  intro u hu
  apply (Ideal.Quotient.eq_zero_iff_mem (I := ideal Z p)).mp
  apply (mem_nonZeroDivisors_iff.mp hn).1
  rw [show Ideal.Quotient.mk (ideal Z p) = residue Z p from rfl,← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hu

theorem nz_iff_dense (hZ : AnalyticSetAt Z p) (hd : AnalyticAt ℂ d p) :
    residue Z p (germAt d p hd) ∈ nonZeroDivisors (LocalRing Z p) ↔
      DenseAlong {z | z ∈ Z ∧ d z ≠ 0} Z p :=
  ⟨dense_of_nz hZ hd,fun h => nz_of_dense h hd (Eventually.of_forall fun _ h' => h'.2)
    (Eventually.of_forall fun _ h' => h'.1)⟩

omit [FiniteDimensional ℂ V] in
theorem DensePart.restrict (hZ : AnalyticSetAt Z p) (h : DensePart S Z p) (hd : AnalyticAt ℂ d p)
    (hdn : DenseAlong {z | z ∈ Z ∧ d z ≠ 0} Z p) :
    DensePart {z | z ∈ S ∧ d z ≠ 0} Z p := by
  refine ⟨h.sub.mono (fun _ hs h' => hs h'.1),?_,?_⟩
  · filter_upwards [hdn,h.dense.eventually_nhds,hd.eventually_analyticAt.eventually_nhds]
      with q hq hqs hqd hqz hn
    apply hq hqz
    filter_upwards [hn.eventually_nhds,hqs,hqd] with w hw hw' hwa hwz
    apply hw' hwz.1
    filter_upwards [hw,hwa.continuousAt.eventually_ne hwz.2] with z hz hne hs using hz ⟨hs,hne⟩
  · apply analytic_congr (image_union h.exceptional (hZ.cut hd))
    exact Eventually.of_forall fun z => by simp only [mem_union,Set.mem_sdiff,mem_ofPred_eq]; tauto

theorem smooth_dense (hZ : AnalyticSetAt Z p) : DenseAlong (smooth Z) Z p := by
  obtain ⟨_,h,_⟩ := dense_patch hZ
  filter_upwards [h.dense,h.sub.eventually_nhds] with q hq hs hz
  exact ((hq hz).and_eventually hs).mono fun _ h' => h'.2 h'.1

omit [FiniteDimensional ℂ V] in
theorem DensePart.clear (h : DensePart S Z p) (hb : Clears S p d)
    (hf : WeakGerm (smooth Z) p f) :
    ∃ u : V → ℂ, AnalyticAt ℂ u p ∧ ∀ᶠ z in 𝓝 p, z ∈ smooth Z → u z = d z * f z := by
  obtain ⟨u,hu,he⟩ := hb.clear _ (hf.restrict h.sub)
  have hg := (weak_of_analytic _ hb.hol).mul hf
  refine ⟨u,hu,?_⟩
  filter_upwards [h.dense,h.sub.eventually_nhds,he.eventually_nhds,hu.eventually_analyticAt,
    hg.near] with q hq hs hqe hqu hqg hqz
  exact dense_agree (hq hqz.1) hs hqz ⟨u,hqu,Eventually.of_forall fun _ _ => rfl⟩ (hqg.reg hqz) hqe

/-- A common denominator valid at every nearby centre, even for functions that
do not extend as weak germs to the original point. -/
theorem common_denominator (hZ : AnalyticSetAt Z p) :
    ∃ d : V → ℂ, ∀ᶠ q in 𝓝 p, ∃ hd : AnalyticAt ℂ d q,
      residue Z q (germAt d q hd) ∈ nonZeroDivisors (LocalRing Z q) ∧
      ∀ f, WeakGerm (smooth Z) q f → ∃ u : V → ℂ, AnalyticAt ℂ u q ∧
        ∀ᶠ z in 𝓝 q, z ∈ smooth Z → u z = d z * f z := by
  obtain ⟨S,h,hc,d,hb⟩ := dense_patch hZ
  obtain ⟨I,fi,G,hG,hgen⟩ := (h.transfer hc).1
  choose u hu he using fun i => h.clear hb (hG i)
  refine ⟨d,?_⟩
  filter_upwards [h.near,hb.nz.eventually_nhds,hb.hol.eventually_analyticAt,hgen,
    Filter.eventually_all.mpr (fun i => (hu i).eventually_analyticAt),
    (Filter.eventually_all.mpr he).eventually_nhds] with q hq hn hd hg ha heu
  refine ⟨hd,nz_of_dense hq.dense hd hn (hq.sub.mono fun _ hs h' => (hs h').1),?_⟩
  intro f hf
  obtain ⟨b,hb,hbe⟩ := hg _ hf
  refine ⟨fun z => ∑ i, b i z * u i z,analytic_sum _ (fun i z => b i z * u i z)
    (fun i _ => (hb i).mul (ha i)),?_⟩
  filter_upwards [hbe,heu] with z hz he' hs
  rw [hz hs,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [he' i hs,mul_left_comm]

end Oka.Third
