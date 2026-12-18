module

public import ANNS.ChapterIII.SimpleSheet

/-! # ANNS III.2.43. Holomorphic local inverses for the projection of the original germ -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

set_option synthInstance.maxHeartbeats 240000
namespace ANNS.ChapterIII.Parametrization
open Filter Set
open scoped Topology Classical
open Oka Oka.Second Oka.FiniteMap Oka.HolGerm Oka.Weak Oka.Third

variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Z T : Set V} {π : V → B} {a : V} {t : V → ℂ}
    {n m k : ℕ} {c : Fin (k+1) → B → ℂ} {d : B → ℂ} {J : B × ℂ → V}

/-- The inverse is evaluated in the ambient space. Both identities are local.
Only points of the given subset are used in the uniqueness assertion. -/
def LocalSheet (π : V → B) (Z : Set V) (z : V) : Prop :=
  AnalyticAt ℂ π z ∧ ∃ s : B → V, AnalyticAt ℂ s (π z) ∧ s (π z) = z ∧
    (∀ᶠ y in 𝓝 (π z), s y ∈ Z ∧ π (s y) = y) ∧
    ∀ᶠ w in 𝓝 z, w ∈ Z → s (π w) = w

theorem LocalSheet.mem (h : LocalSheet π Z a) : a ∈ Z := by
  obtain ⟨_,s,_,he,hu,_⟩ := h
  exact he ▸ hu.self_of_nhds.1

theorem LocalSheet.congr (h : LocalSheet π Z a) (e : ∀ᶠ z in 𝓝 a, z ∈ Z ↔ z ∈ T) :
    LocalSheet π T a := by
  obtain ⟨hf,s,hs,he,hu,hv⟩ := h
  refine ⟨hf,s,hs,he,?_,(e.and hv).mono fun _ h' ht ↦ h'.2 (h'.1.mpr ht)⟩
  filter_upwards [hu,hs.continuousAt.eventually (by rw [he]; exact e)] with y hy hy'
  exact ⟨hy'.mp hy.1,hy.2⟩

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ B]

theorem local_sheet (H : Oka.Third.Chart π Z a t c d J) :
    ∀ᶠ z in 𝓝 a, z ∈ patch π Z d → LocalSheet π Z z := by
  have h := H.dom
  have hπ := h.hol.continuousAt.tendsto
  rw [h.center] at hπ
  filter_upwards [H.forward.eventually_nhds,H.left.eventually_nhds,
    h.hol.eventually_analyticAt,(h.graph_hol H.model.hol).eventually_analyticAt,
    hπ.eventually H.cover.near,
    (h.graph_tendsto H.model.hol).eventually H.right.eventually_nhds] with z
      hfor hleft hz hg hcov hright hZ
  let q := graph π t z
  have hq : q ∈ good c d := hfor.self_of_nhds hZ
  have hl : J q = z := hleft.self_of_nhds hZ
  obtain ⟨s,hs,he,hu,hv⟩ := simple_lift hcov hq
  have hj : AnalyticAt ℂ J q := (hright.self_of_nhds hq).1
  refine ⟨hz,J ∘ s,hj.comp_of_eq hs he,congrArg J he |>.trans hl,?_,?_⟩
  · have ht : Tendsto s (𝓝 (π z)) (𝓝 q) := by rw [← he]; exact hs.continuousAt
    filter_upwards [hu,ht.eventually hright] with y hy hy'
    have hJ := hy' hy.1
    exact ⟨hJ.2.1.1,(congrArg Prod.fst hJ.2.2).trans hy.2⟩
  filter_upwards [hfor,hleft,hg.continuousAt.eventually hv,
    hz.continuousAt.eventually (hcov.analytic.continuousAt.eventually_ne hZ.2)]
    with w hw hw' hsw hdw hzw
  have hwZ : w ∈ patch π Z d := ⟨hzw,hdw⟩
  exact (congrArg J (hsw (hw hwZ))).trans (hw' hwZ)

end ANNS.ChapterIII.Parametrization
