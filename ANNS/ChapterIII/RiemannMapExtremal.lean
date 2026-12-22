module

public import ANNS.ChapterIII.RiemannMapFamily
public import ANNS.ChapterIII.RiemannMapHurwitz
public import ANNS.ChapterIII.RiemannMapMontel

/-! # ANNS III.2.176. Attainment of the extremum at a second point. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

def values (U : Set ℂ) (a b : ℂ) : Set ℝ := {r | ∃ f, Candidate U a f ∧ ‖f b‖ = r}

theorem candidate_limit (ho : IsOpen U) (hc : IsPreconnected U)
    (ha : a ∈ U) (hb : b ∈ U) {F : ℕ → ℂ → ℂ} (h : ∀ i,Candidate U a (F i))
    (hf : AnalyticOnNhd ℂ f U) (ht : TendstoLocallyUniformlyOn F f atTop U)
    (hn : 0 < ‖f b‖) : Candidate U a f := by
  have h₀ : f a = 0 :=
    tendsto_nhds_unique (ht.tendsto_at ha)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (h i).zero.symm))
  have hv (c : ℂ) : ¬EqOn f (fun _ => c) U := by
    intro he
    have e : f b = 0 := (he hb).trans ((he ha).symm.trans h₀)
    exact (norm_pos_iff.mp hn) e
  refine ⟨hf,?_,injective_limit ho hc (fun i => (h i).analytic) (fun i => (h i).inj)
    hf hv ht,h₀⟩
  have hm (x : ℂ) (hx : x ∈ U) : ‖f x‖ ≤ 1 :=
    le_of_tendsto (ht.tendsto_at hx).norm (Eventually.of_forall fun i => ((h i).lt_one hx).le)
  intro x hx
  refine inside.mpr (lt_of_not_ge (fun he => hv (f x) ?_))
  exact Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hc ho hf.differentiableOn hx
    (fun _ hy => (hm _ hy).trans he)

theorem extremal (ho : IsOpen U) (hc : IsPreconnected U) (ha : a ∈ U) (hb : b ∈ U)
    (hne : b ≠ a) (h : Candidate U a f) :
    ∃ g,Candidate U a g ∧ ∀ k,Candidate U a k → ‖k b‖ ≤ ‖g b‖ := by
  have ne : (values U a b).Nonempty := ⟨_,f,h,rfl⟩
  have bd : BddAbove (values U a b) := by
    refine ⟨1,?_⟩
    rintro _ ⟨k,hk,rfl⟩
    exact (hk.lt_one hb).le
  have pos : 0 < sSup (values U a b) :=
    (h.pos ha hb hne).trans_le (le_csSup bd ⟨f,h,rfl⟩)
  obtain ⟨s,_,hs,h'⟩ := exists_seq_tendsto_sSup ne bd
  change ∀ i,∃ g,Candidate U a g ∧ ‖g b‖ = s i at h'
  choose F hF he using h'
  obtain ⟨g,φ,hφ,hg,ht⟩ := montel ho (fun i => (hF i).analytic)
    (fun _ hK _ => ⟨1,fun i _ hx => ((hF i).lt_one (hK hx)).le⟩)
  have hg' : ‖g b‖ = sSup (values U a b) :=
    tendsto_nhds_unique (ht.tendsto_at hb).norm ((hs.comp hφ.tendsto_atTop).congr'
      (Eventually.of_forall fun i => (he (φ i)).symm))
  exact ⟨g,candidate_limit ho hc ha hb (fun i => hF (φ i)) hg ht (hg'.symm ▸ pos),
    fun k hk => (le_csSup bd (show ‖k b‖ ∈ values U a b from ⟨k,hk,rfl⟩)).trans_eq hg'.symm⟩

end ANNS.ChapterIII.Uniformization
