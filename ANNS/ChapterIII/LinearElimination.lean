module

public import ANNS.ChapterIII.DistinguishedFamily
public import Oka.Parametrization

/-! # ANNS III.2.43. One finite projection step with its linear map retained -/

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

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ B]

theorem containing_equation {E : Set (B × ℂ)} (hE : AnalyticSetAt E 0)
    (hn : ¬ ∀ᶠ z in 𝓝 (0 : B × ℂ), z ∈ E) :
    ∃ (L : (B × ℂ) ≃L[ℂ] (B × ℂ)) (j : ℕ) (c : Fin (j+1) → B → ℂ),
      (∀ i, AnalyticAt ℂ (c i) 0) ∧ (∀ x, c (Fin.last j) x = 1) ∧
      (∀ y, polynomialFamily c (0,y) = 0 → y = 0) ∧
      ∀ᶠ z in 𝓝 (0 : B × ℂ), z ∈ E → L.symm z ∈ hypersurface c := by
  obtain ⟨m,F,hF,he⟩ := hE
  have hi : ∃ i, ¬ ∀ᶠ w in 𝓝 (0 : B × ℂ), F i w = 0 := by
    by_contra! hh
    exact hn ((he.and (Filter.eventually_all.mpr hh)).mono fun _ hz ↦ hz.1.mpr hz.2)
  obtain ⟨i,hi⟩ := hi
  obtain ⟨L,j,c,hc,ht,h0,h⟩ := prepare_linear (hF i) hi
  refine ⟨L,j,c,hc,ht,h0,?_⟩
  filter_upwards [he,(linear_tendsto_zero L.symm).eventually h] with z hz hu hE
  exact hu.mp (by rw [L.apply_symm_apply]; exact hz.mp hE i)

theorem project_one {ρ : V →L[ℂ] B × ℂ} (h : Small ρ Z a) (hs : Function.Surjective ρ)
    (hn : ¬ ∀ᶠ x in 𝓝 (0 : B × ℂ), x ∈ ρ '' Z) :
    ∃ (τ : V →L[ℂ] B) (T : Set V), Function.Surjective τ ∧ Small τ T a ∧
      ∀ᶠ z in 𝓝 a, z ∈ Z ↔ z ∈ T := by
  obtain ⟨L,_,c,hc,ht,h0,he⟩ := containing_equation
    (local_image h.small h.center h.space h.hol) hn
  have hh : ∀ᶠ z in 𝓝 a, z ∈ Z → (L.symm ∘ ρ) z ∈ hypersurface c := by
    have hu := h.hol.continuousAt.tendsto
    rw [h.center] at hu
    exact (hu.eventually he).mono fun z hz hZ ↦ hz ⟨z,hZ,rfl⟩
  let τ := (ContinuousLinearMap.fst ℂ B ℂ).comp (L.symm.toContinuousLinearMap.comp ρ)
  refine ⟨τ,_,?_,(h.rotate L).step ht hc h0 hh,?_⟩
  · intro y
    obtain ⟨z,hz⟩ := hs (L (y,0))
    exact ⟨z,show (L.symm (ρ z)).1 = y by rw [hz,L.symm_apply_apply]⟩
  exact hh.mono fun _ hz ↦ ⟨fun h' ↦ ⟨h',hz h'⟩,And.left⟩

end ANNS.ChapterIII.Parametrization
