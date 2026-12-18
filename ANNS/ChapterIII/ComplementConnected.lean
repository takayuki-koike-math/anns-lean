module

public import ANNS.ChapterIII.CrossingClosures
public import Oka.PrimeCoherence

/-! # ANNS III.2.43. The complement of a hypersurface is connected by the Riemann extension theorem -/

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

variable {E G H U : Set B} {p : B}

theorem flag_analytic (ho : IsOpen E) (hg : IsOpen G) (hh : IsOpen H)
    (he : E ⊆ G ∪ H) (hne : ¬ (E ∩ (G ∩ H)).Nonempty) (hp : p ∈ E) :
    AnalyticAt ℂ (flag G) p := by
  rcases he hp with h | h
  · apply (analyticAt_const (v := (1:ℂ))).congr
    filter_upwards [hg.mem_nhds h] with x hx using (show flag G x = 1 from ite_eq_left hx).symm
  apply (analyticAt_const (v := (0:ℂ))).congr
  filter_upwards [ho.mem_nhds hp,hh.mem_nhds h] with x hx hx'
  exact (show flag G x = 0 from ite_eq_right fun hn ↦ hne ⟨x,hx,hn,hx'⟩).symm

def away (U : Set B) (d : B → ℂ) := {x | x ∈ U ∧ d x ≠ 0}

theorem away_open (ho : IsOpen U) (hd : AnalyticOnNhd ℂ d U) : IsOpen (away U d) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,hn⟩
  exact Filter.inter_mem (ho.mem_nhds hx) ((hd x hx).continuousAt.eventually_ne hn)

theorem away_dense (ho : IsOpen U) (hu : IsPreconnected U) (hd : AnalyticOnNhd ℂ d U)
    (hn : (away U d).Nonempty) : U ⊆ closure (away U d) := by
  rintro x hx
  obtain ⟨p,hp,hne⟩ := hn
  by_contra h
  have hz : d =ᶠ[𝓝 x] 0 := by
    filter_upwards [ho.mem_nhds hx,isClosed_closure.isOpen_compl.mem_nhds h] with y hy hy'
    exact Classical.byContradiction fun hyz ↦ hy' (subset_closure ⟨hy,hyz⟩)
  exact hne (hd.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hu hx hz hp)

theorem away_connected [FiniteDimensional ℂ B] (ho : IsOpen U) (hu : IsPreconnected U)
    (hd : AnalyticOnNhd ℂ d U) (hn : (away U d).Nonempty) : IsConnected (away U d) := by
  refine ⟨hn,?_⟩
  intro G H hg hh he hG hH
  by_contra hne
  obtain ⟨p,hp,hpg,hph⟩ := common_boundary (E := away U d) hu (fun _ hx ↦ hx.1) (away_dense ho hu hd hn) he hG hH
  have hf : ∀ᶠ z in 𝓝 p, d z ≠ 0 → AnalyticAt ℂ (flag G) z ∧ ‖flag G z‖ ≤ 1 := by
    filter_upwards [ho.mem_nhds hp] with z hz hz'
    exact ⟨flag_analytic (away_open ho hd) hg hh he hne ⟨hz,hz'⟩,flag_bound _ _⟩
  obtain ⟨F,hF,heq⟩ := Oka.Extension.riemann (hd p hp) hf
  exact flag_closure hne hpg hph hF.continuousAt (heq.mono fun _ hx hz ↦ hx hz.2)

end ANNS.ChapterIII.Parametrization
