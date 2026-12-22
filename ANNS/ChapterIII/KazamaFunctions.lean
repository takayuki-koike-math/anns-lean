module

public import ANNS.ChapterIII.KazamaRotation

/-! # ANNS III.2.199. The actual compact-open space of holomorphic functions on an open fibre domain -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1220000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama

open Set Filter Function Metric ANNS
open scoped Topology
open Oka.Grauert.Laurent
variable {u z : ℂ} {θ : ℝ} {n : ℕ}
variable {U V : Opens ℂ}
open Topology

def starPlane : Opens ℂ := ⟨{0}ᶜ,isClosed_singleton.isOpen_compl⟩

theorem star_mem : z ∈ starPlane ↔ z ≠ 0 := Iff.rfl

def extend (f : C(↥U,ℂ)) (w : ℂ) : ℂ := if hw : w ∈ U then f ⟨w,hw⟩ else 0

theorem extend_eq (f : C(↥U,ℂ)) (hz : z ∈ U) : extend f z = f ⟨z,hz⟩ := dite_eq_left hz

def Hol (U : Opens ℂ) : Submodule ℂ C(↥U,ℂ) where
  carrier := {f | AnalyticOnNhd ℂ (extend f) U}
  add_mem' := by
    intro f g hf hg
    have e : extend (f+g) = extend f + extend g := by
      ext1 z
      by_cases h : z ∈ U <;> simp [extend,h]
    change AnalyticOnNhd ℂ (extend (f+g)) U
    rw [e]
    exact AnalyticOnNhd.add hf hg
  zero_mem' := by
    have e : extend (U:=U) 0 = fun _ => 0 := by funext z;simp [extend]
    change AnalyticOnNhd ℂ (extend 0) U
    rw [e]
    exact analyticOnNhd_const
  smul_mem' := by
    intro a f hf
    have e : extend (a • f) = fun z => a * extend f z := by
      ext1 z
      by_cases h : z ∈ U <;> simp [extend,h]
    change AnalyticOnNhd ℂ (extend (a • f)) U
    rw [e]
    exact analyticOnNhd_const.mul hf

def make {f : ℂ → ℂ} (h : AnalyticOnNhd ℂ f U) : Hol U :=
  ⟨⟨fun z => f z.val,continuousOn_iff_continuous_domRestrict.mp h.continuousOn⟩,by
    intro z hz
    exact (h z hz).congr ((U.isOpen.eventually_mem hz).mono (fun w hw =>
      by rw [extend_eq _ hw];rfl))⟩

theorem make_eq {f : ℂ → ℂ} (h : AnalyticOnNhd ℂ f U) (hz : z ∈ U) :
    extend (make h).val z = f z := extend_eq _ hz

theorem hol_closed (U : Opens ℂ) : IsClosed (Hol U : Set C(↥U,ℂ)) := by
  apply isClosed_iff_forall_filter.mpr
  intro f l hl hS ht
  have t : Tendsto id l (𝓝 f) := tendsto_id'.mpr ht
  have s : ∀ᶠ g in l,g ∈ Hol U := le_principal_iff.mp hS
  have e : TendstoLocallyUniformlyOn extend (extend f) l U := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact U.isOpen).mpr
    intro K hK hk
    have j : IsCompact ((Subtype.val : U → ℂ) ⁻¹' K) := by
      rw [(IsEmbedding.subtypeVal).isCompact_iff,image_preimage_eq_inter_range,
        Subtype.range_coe,inter_eq_self_of_subset_left hK]
      exact hk
    have m := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp t _ j
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp m ε hε] with g hg
    intro z hz
    rw [extend_eq f (hK hz),extend_eq g (hK hz)]
    exact hg ⟨z,hK hz⟩ hz
  exact (e.differentiableOn (s.mono fun g hg =>
    (show AnalyticOnNhd ℂ (extend g) U from hg).differentiableOn) U.isOpen).analyticOnNhd U.isOpen

instance hol_complete (U : Opens ℂ) : CompleteSpace (Hol U) :=
  (hol_closed U).isComplete.completeSpace_coe

abbrev Functions := ↥(Hol starPlane)

theorem holo (f : Functions) : OnPunctured (extend f.val) := f.property

def ev (z : U) : Hol U →L[ℂ] ℂ :=
  (ContinuousMap.evalCLM ℂ z).comp (Hol U).subtypeL

end ANNS.ChapterIII.Kazama

