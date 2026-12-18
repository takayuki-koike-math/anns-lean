module

public import ANNS.ChapterIII.LinearDominant
public import ANNS.ChapterIII.IntegralDimension
public import Mathlib.LinearAlgebra.Projection

/-! # ANNS III.2.43. The number of base coordinates and the linear change in formula (160) -/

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

abbrev Change (n m : ℕ) := Space n ≃L[ℂ] Space m × Space (n-m)
def project (L : Change n m) (z : Space n) : Space m := (L z).1

theorem coordinates (π : Space n →L[ℂ] Space m) (hs : Function.Surjective π) :
    ∃ L : Change n m, project L = π := by
  let f := π.toLinearMap
  have hf : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hs
  obtain ⟨q,hq⟩ := (LinearMap.ker f).exists_isCompl
  let e := LinearMap.equivProdOfSurjectiveOfIsCompl f
    ((LinearMap.ker f).projectionOnto q hq) hf (Submodule.range_projectionOnto hq)
    (by rw [Submodule.ker_projectionOnto]; exact hq)
  have h := f.finrank_range_add_finrank_ker
  rw [hf,finrank_top] at h
  have hd : Module.finrank ℂ (LinearMap.ker f) = Module.finrank ℂ (Space (n-m)) := by
    simp only [Space,Module.finrank_pi,Fintype.card_fin] at h ⊢
    omega
  let j := LinearEquiv.ofFinrankEq _ _ hd
  exact ⟨(e.trans ((LinearEquiv.refl ℂ _).prodCongr j)).toContinuousLinearEquiv,rfl⟩

theorem project_analytic (L : Change n m) (x : Space n) : AnalyticAt ℂ (project L) x :=
  analyticAt_fst.comp (L.analyticAt x)

theorem formula_160 {A : Set (Space n)} (hA : AnalyticSetAt A 0) (ha : 0 ∈ A)
    (hd : ringKrullDim (Oka.Third.LocalRing A 0) = m) :
    ∃ (L : Change n m) (T : Set (Space n)), Dominant (project L) T 0 ∧
      ∀ᶠ z in 𝓝 0, z ∈ A ↔ z ∈ T := by
  obtain ⟨j,π,T,hs,h,he⟩ := linear_dominant hA ha
  have ej : m = j := by
    exact_mod_cast hd.symm.trans ((dimension_of_germ he).trans (dominant_dimension h))
  subst j
  obtain ⟨L,hL⟩ := coordinates π hs
  exact ⟨L,T,hL.symm ▸ h,he⟩

end ANNS.ChapterIII.Parametrization
