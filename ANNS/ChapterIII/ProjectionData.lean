module

public import ANNS.ChapterIII.FibreCardinality
public import ANNS.ChapterIII.ComplementConnected

/-! # ANNS III.2.43. A common neighbourhood for the projection and all its regular sheets -/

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

structure ProjectionData (π : V → B) (Z : Set V) (U : Set B) (d : B → ℂ) : Prop where
  base : IsOpen U
  analytic : AnalyticOnNhd ℂ d U
  finite : ∀ p ∈ U, FiniteAt π Z p
  onto : U ⊆ π '' Z
  dense : ∀ p ∈ U, ∀ z ∈ Points π Z p, ∃ᶠ w in 𝓝 z, w ∈ patch π Z d
  sheet : ∀ p ∈ away U d, ∀ z ∈ Points π Z p, LocalSheet π Z z

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ B]

theorem projection_near (H : Oka.Third.Chart π Z a t c d J) (hp : (ideal Z a).IsPrime) :
    ∀ᶠ p in 𝓝 (0 : B), AnalyticAt ℂ d p ∧ FiniteAt π Z p ∧ p ∈ π '' Z ∧
      (∀ z ∈ Points π Z p, ∃ᶠ w in 𝓝 z, w ∈ patch π Z d) ∧
      (d p ≠ 0 → ∀ z ∈ Points π Z p, LocalSheet π Z z) := by
  filter_upwards [H.cover.analytic.eventually_analyticAt,H.dom.finiteAt,H.dom.onto,
    H.dom.small (H.dense hp).dense,H.dom.small (local_sheet H)] with p ha hf ho hd hs
  refine ⟨ha,hf,ho,fun z hz ↦ hd z hz hz.1,fun hn z hz ↦ hs z hz ⟨hz.1,?_⟩⟩
  rwa [hz.2]

theorem projection_basis (H : Oka.Third.Chart π Z a t c d J) (hp : (ideal Z a).IsPrime) :
    ∃ D ∈ 𝓝 (0 : B), ∀ U ⊆ D, IsOpen U → ProjectionData π Z U d := by
  obtain ⟨D,hd,he⟩ := eventually_iff_exists_mem.mp (projection_near H hp)
  refine ⟨D,hd,fun U hu ho ↦ ⟨ho,fun p h ↦ (he p (hu h)).1,fun p h ↦ (he p (hu h)).2.1,
    fun {p} h ↦ (he p (hu h)).2.2.1,fun p h ↦ (he p (hu h)).2.2.2.1,?_⟩⟩
  exact fun p h ↦ (he p (hu h.1)).2.2.2.2 h.2

theorem ProjectionData.lifts {U : Set B} (P : ProjectionData π Z U d) (p : B) (hp : p ∈ U)
    (z : V) (hz : z ∈ Points π Z p) : Lifts π Z z := by
  have hf := P.finite p hp
  have hh := P.dense p hp z hz
  have hu : ∀ᶠ w in 𝓝 z, π w ∈ U :=
    (hf.hol z hz).continuousAt.eventually (P.base.eventually_mem (hz.2.symm ▸ hp))
  intro F hF
  exact lifts_of_frequent (hz.2.symm ▸ hf) hz.1
    ((hh.and_eventually hu).mono fun w hw ↦ P.sheet _ ⟨hw.2,hw.1.2⟩ w ⟨hw.1.1,rfl⟩) hF

end ANNS.ChapterIII.Parametrization
