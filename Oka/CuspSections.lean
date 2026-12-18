module

public import Oka.CuspMap

/-! On the cusp, every weak section lifts uniquely to the parametrizing line. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cusp
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Third Second FiniteMap Intrinsic Transfer SiteSections AnalyticSheaf
local notation "𝒪" => structureOn (ℂ × ℂ) curve
local notation "ℙ" => finite.subspaceRing
local notation "M" => weakHolomorphic (ℂ × ℂ) curve
local notation "S" => regularLocus (ℂ × ℂ) curve
variable {U : Opens curve}

def overPoint (x : U) : pre finite.map U :=
  ⟨⟨ratio x.val.val,mem_univ _⟩,by
    change point (ratio x.val.val) ∈ U
    rw [show point (ratio x.val.val) = x.val from Subtype.ext (right x.val.property)]
    exact x.property⟩

theorem hol_line (s : Sec (ℙ) U) :
    ∃ f : ℂ → ℂ, ∀ t : pre finite.map U, AnalyticAt ℂ f t.val.val ∧
      scalarValue ℂ line t s = f t.val := by
  obtain ⟨f,he,hf⟩ := represent ℂ line line subset_rfl (pre finite.map U) s
  refine ⟨f,?_⟩
  intro t
  obtain ⟨g,hg,hg'⟩ := (regular_iff t.val.property).mp (hf t)
  exact ⟨(holNear_analytic.mp hg).congr (hg'.mono fun z hz => hz (mem_univ _)),
    he t ⟨t.val.property⟩⟩

theorem ratio_composition {z : ℂ × ℂ} (hz : z ∈ curve) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f (ratio z)) : WeakGerm (smooth curve) z (f ∘ ratio) := by
  refine ⟨‖f (ratio z)‖+1,by positivity,?_⟩
  have ht := (ratio_continuous hz).eventually (hf.eventually_analyticAt.and
    (hf.continuousAt.norm.eventually_lt_const (lt_add_one _)))
  filter_upwards [eventually_nhdsWithin_iff.mp ht] with w hw hs
  have ha := ratio_analytic (smooth_eq ▸ hs)
  exact ⟨⟨f ∘ ratio,(hw hs.1).1.comp ha,Eventually.of_forall fun _ _ => rfl⟩,(hw hs.1).2.le⟩

def restrictSection (s : Sec (ℙ) U) : Sec (M) U :=
  (show WeakSection (ℂ × ℂ) curve (S) U from
    ⟨fun x _ => scalarValue ℂ line (overPoint x) s,by
      obtain ⟨f,hf⟩ := hol_line s
      refine TopCat.PrelocalPredicate.sheafifyOf (P := weakPredicate (ℂ × ℂ) curve (S)) (U := U)
        (f := fun x _ => scalarValue ℂ line (overPoint x) s) ?_
      exact ⟨f ∘ ratio,fun x => weakNear_flat.mpr
        (ratio_composition x.val.property (hf (overPoint x)).1),
        fun x _ => (hf (overPoint x)).2.symm⟩⟩)

theorem lift_exists (s : Sec (M) U) :
    ∃ f : ℂ → ℂ, (∀ t : pre finite.map U, AnalyticAt ℂ f t.val.val) ∧
      ∀ (x : U) (hx : PLift (x.val.val ∈ (S))), f (ratio x.val.val) =
        evalAt (ℂ × ℂ) curve (S) (regular_subset _ _) x hx s := by
  obtain ⟨g,he,hg⟩ := along_rep _ _ _ (regular_subset (ℂ × ℂ) curve) U s
  have ex : ∃ f : ℂ → ℂ, (point 0 ∈ U → AnalyticAt ℂ f 0) ∧
      ∀ t, t ≠ 0 → f t = g (param t) := by
    by_cases hx : point 0 ∈ U
    · have hw : WeakGerm (smooth curve) 0 g := by
        have hh : WeakGerm (smooth curve) (param 0) g := weakNear_flat.mp (hg ⟨point 0,hx⟩)
        rwa [param_zero] at hh
      obtain ⟨F,hF,hFe⟩ := parametrization.extend hw
      refine ⟨fun t => if t = 0 then F 0 else g (param t),fun _ => hF.congr ?_,
        fun t ht => ite_eq_right ht⟩
      filter_upwards [hFe] with t ht
      by_cases h : t = 0
      · simp [h]
      · simp only [ite_eq_right h]; exact ht h
    · exact ⟨g ∘ param,fun h => (hx h).elim,fun _ _ => rfl⟩
  obtain ⟨f,h0,hf⟩ := ex
  refine ⟨f,?_,?_⟩
  · intro t
    have ht : point t.val.val ∈ U := t.property
    by_cases hn : t.val.val = 0
    · rw [hn] at ht ⊢
      exact h0 ht
    have hw : WeakGerm (smooth curve) (param t.val.val) g :=
      weakNear_flat.mp (hg ⟨point t.val.val,ht⟩)
    have hs : ∀ᶠ u in 𝓝 t.val.val, param u ∈ smooth curve := by
      rw [smooth_eq]
      filter_upwards [continuousAt_id.eventually_ne hn] with u hu
      exact ⟨param_mem u,pow_ne_zero 2 hu⟩
    obtain ⟨a,ha,hag⟩ := hw.reg hs.self_of_nhds
    have ht' := param_analytic t.val.val
    apply (ha.comp ht').congr
    filter_upwards [hs,ht'.continuousAt.tendsto.eventually hag,continuousAt_id.eventually_ne hn]
      with u hu hgu hne using (hgu hu).trans (hf u hne).symm
  · intro x hx
    have hpart : x.val.val ∈ part := smooth_eq ▸ (show x.val.val ∈ smooth curve from hx.down)
    have hn : ratio x.val.val ≠ 0 := by
      intro hn
      have e := right x.val.property
      rw [hn,param_zero] at e
      exact hpart.2 (congrArg Prod.fst e.symm)
    rw [hf _ hn,right x.val.property]
    exact (he x hx).symm

end Oka.Cusp
