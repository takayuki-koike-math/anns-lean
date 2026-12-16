module

public import Oka.RationalInverse

/-! On the dense complement the two holomorphic maps are mutually inverse. A germ at one point is cut off from the other points in its fibre. -/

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

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ B] in
theorem cut_germ (h : FiniteAt π Z (π a)) (ha : a ∈ Z) (hf : WeakGerm (patch π Z d) a f) :
    ∃ (g : V → ℂ) (M : ℝ), g =ᶠ[𝓝 a] f ∧ 0 ≤ M ∧
      ∀ᶠ x in 𝓝 (π a), ∀ z ∈ Points π Z x, z ∈ patch π Z d →
        Regular (patch π Z d) g z ∧ ‖g z‖ ≤ M := by
  obtain ⟨K⟩ := h.separation
  let q : Points π Z (π a) := ⟨a,ha,rfl⟩
  let g := fun z => if z ∈ K.U q then f z else 0
  obtain ⟨M,hm,he⟩ := hf
  have hg : ∀ᶠ z in 𝓝 a, z ∈ K.U q := (K.isOpen q).mem_nhds (K.mem q)
  refine ⟨g,M,hg.mono (fun _ hz => ite_eq_left hz),hm,?_⟩
  filter_upwards [K.cover,K.small q he] with x hx hs z hz hp
  obtain ⟨u,hu⟩ := hx z hz
  by_cases e : q = u
  · subst u
    obtain ⟨⟨b,hb,hbe⟩,hb'⟩ := hs z ⟨⟨hz.1,hu⟩,hz.2⟩ hp
    refine ⟨⟨b,hb,?_⟩,by simpa only [g,ite_eq_left hu] using hb'⟩
    filter_upwards [hbe,(K.isOpen q).mem_nhds hu] with w hw hw' hwz
    exact (hw hwz).trans (ite_eq_left hw').symm
  · have he' (w) (hw : w ∈ K.U u) : g w = 0 :=
      ite_eq_right (fun h => e (K.unique q u w h hw))
    refine ⟨⟨fun _ => 0,analyticAt_const,?_⟩,by rw [he' z hu,norm_zero]; exact hm⟩
    filter_upwards [(K.isOpen u).mem_nhds hu] with w hw _ using (he' w hw).symm

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ B] in
theorem Chart.forward (H : Chart π Z a t c d J) :
    ∀ᶠ z in 𝓝 a, z ∈ patch π Z d → graph π t z ∈ good c d :=
  H.model.contains.mono fun _ h hz => ⟨h hz.1,hz.2⟩

theorem Chart.right (H : Chart π Z a t c d J) :
    ∀ᶠ w in 𝓝 ((0 : B),t a), w ∈ good c d →
      AnalyticAt ℂ J w ∧ J w ∈ patch π Z d ∧ graph π t (J w) = w := by
  filter_upwards [H.inverse,H.model.image H.dom,H.dom.graph_small t H.left]
    with w hw him hl hg
  obtain ⟨z,hz,rfl⟩ := him.mpr hg.1
  have hs : z ∈ patch π Z d := ⟨hz,hg.2⟩
  rw [hl z ⟨hz,rfl⟩ hs]
  exact ⟨hw hg.2,hs,rfl⟩

theorem Chart.smooth (H : Chart π Z a t c d J) :
    ∀ᶠ z in 𝓝 a, z ∈ patch π Z d → z ∈ Third.smooth Z := by
  let F := graph π t
  have h := H.dom
  have hπ := h.hol.continuousAt.tendsto
  rw [h.center] at hπ
  filter_upwards [H.forward,H.model.contains.eventually_nhds,H.left.eventually_nhds,
    (h.graph_hol H.model.hol).eventually_analyticAt,hπ.eventually H.cover.near,
    (h.graph_tendsto H.model.hol).eventually H.right.eventually_nhds] with z
      hz hzc hzl hza hzd hzr hs
  have hg := hz hs
  have hm : F z ∈ Third.smooth (hypersurface c) :=
    simple_smooth (q := F z) hzd.top hzd.coeff hg.1 (hzd.sep.self_of_nhds hs.2)
  obtain ⟨hw,ρ,hρ,hre⟩ := hm
  have hj := (hzr.self_of_nhds hg).1
  have hr := hre.self_of_nhds.2 hw
  have he : AnalyticAt ℂ (ρ ∘ F) z := hρ.comp hza
  have hr' : Tendsto (ρ ∘ F) (𝓝 z) (𝓝 (F z)) := by
    have hu := he.continuousAt.tendsto
    rwa [show (ρ ∘ F) z = F z from hr] at hu
  have hd : ∀ᶠ w in 𝓝 (F z), d w.1 ≠ 0 :=
    (hzd.analytic.comp_of_eq analyticAt_fst rfl).continuousAt.eventually_ne hs.2
  refine ⟨hs.1,J ∘ ρ ∘ F,hj.comp_of_eq he hr,?_⟩
  filter_upwards [hza.continuousAt.tendsto.eventually hre,hr'.eventually hzr,
    hr'.eventually hd,hza.continuousAt.tendsto.eventually hd,hzc,hzl]
    with u hu hru hdu hnu huc hul
  refine ⟨(hru ⟨hu.1,hdu⟩).2.1.1,fun h' => ?_⟩
  change J (ρ (F u)) = u
  rw [hu.2 (huc h')]
  exact hul ⟨h',hnu⟩

end Oka.Third
