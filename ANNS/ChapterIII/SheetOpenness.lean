module

public import ANNS.ChapterIII.LocalSheet
public import Oka.AnalyticImage

/-! # ANNS III.2.43. Openness also above exceptional values, by analytic images of the separated germs -/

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

/-- Neighbourhood lifting at a point of the subspace. -/
def Lifts (π : V → B) (Z : Set V) (a : V) : Prop :=
  ∀ {P : V → Prop}, (∀ᶠ z in 𝓝 a, P z) →
    ∀ᶠ y in 𝓝 (π a), ∃ z ∈ Points π Z y, P z

theorem LocalSheet.lifts (h : LocalSheet π Z a) : Lifts π Z a := by
  obtain ⟨_,s,hs,he,hr,_⟩ := h
  intro P hP
  filter_upwards [hr,hs.continuousAt.eventually (by rw [he]; exact hP)] with y hy hy'
  exact ⟨s y,hy,hy'⟩

theorem analytic_interior {E : Set B} {p : B} (h : AnalyticSetAt E p)
    (hf : ∃ᶠ x in 𝓝 p, x ∈ interior E) : E ∈ 𝓝 p := by
  obtain ⟨n,f,ha,he⟩ := h
  have hz (i) : ∀ᶠ x in 𝓝 p, f i x = 0 := by
    by_contra hn
    have hn' : ∃ᶠ x in 𝓝 p, f i x ≠ 0 := by simpa only [Filter.Frequently,not_not] using hn
    obtain ⟨x,hx,hx',h'⟩ := (hf.and_eventually
      ((dense_near (ha i) hn').and he.eventually_nhds)).exists
    obtain ⟨y,hy,hy',he'⟩ := (hx'.and_eventually
      ((show ∀ᶠ y in 𝓝 x, y ∈ E from mem_interior_iff_mem_nhds.mp hx).and h')).exists
    exact hy (he'.mp hy' i)
  exact (he.and (Filter.eventually_all.mpr hz)).mono fun _ hx ↦ hx.1.mpr hx.2

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ B]

theorem lifts_of_frequent (h : FiniteAt π Z (π a)) (ha : a ∈ Z)
    (hf : ∃ᶠ z in 𝓝 a, LocalSheet π Z z) : Lifts π Z a := by
  obtain ⟨S⟩ := h.separation
  let q : Points π Z (π a) := ⟨a,ha,rfl⟩
  have hπ := h.hol a q.property
  have he := local_image (S.small q) q.property.2 (S.analytic q) hπ
  have hi : π '' (Z ∩ S.U q) ∈ 𝓝 (π a) := by
    apply analytic_interior he
    intro hno
    obtain ⟨z,hz,hq,hn⟩ := (hf.and_eventually
      (((S.isOpen q).eventually_mem (S.mem q)).and
        (hπ.continuousAt.eventually hno))).exists
    apply hn
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hz.lifts ((S.isOpen q).eventually_mem hq)] with p hp
    obtain ⟨w,hw,hw'⟩ := hp
    exact ⟨w,⟨hw.1,hw'⟩,hw.2⟩
  intro P hP
  filter_upwards [hi,S.small q hP] with p hp hs
  obtain ⟨z,hz,rfl⟩ := hp
  exact ⟨z,⟨hz.1,rfl⟩,hs z ⟨hz,rfl⟩⟩

end ANNS.ChapterIII.Parametrization
