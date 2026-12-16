module

public import ANNS.ChapterIII.AnalyticIdeals
public import Oka.FiniteModelAtlas
public import Oka.UniformStationary
public import Oka.GlobalConstants
public import Oka.SteinCartan

/-! # ANNS III.1.44. Stationarity on one neighbourhood of a compact set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII
open Coherence
open Oka.Stein Oka.Grauert
variable {n : ℕ} {Ω : Opens (Fin n → ℂ)} {M : analyticModule Ω}
    {K : Set Ω} {T : Type}

/-- Equality on the whole site of opens inside U, not just on Γ(U, M). -/
def AgreeOn (G H : M.Submodule) (U : Opens Ω) : Prop :=
  ∀ W ≤ U, G.obj (op W) = H.obj (op W)

namespace Strong
abbrev functions (Ω : Opens (Fin n → ℂ)) := manifold (Fin n → ℂ) Ω
abbrev atlas (Ω : Opens (Fin n → ℂ)) := finite_model_atlas (Fin n → ℂ) Ω
abbrev thick (Ω : Opens (Fin n → ℂ)) := (functions Ω).trivialThickening
abbrev scalars (Ω : Opens (Fin n → ℂ)) := Atlas.scalars (atlas Ω)

theorem sum (hM : Coherent M) (G : T → M.Submodule)
    (hG : ∀ i, Coherent (G i).toSheafOfModules) :
    Coherent (⨆ t, G t).toSheafOfModules := by
  let _ : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  exact (coherent_iff_oka _).mpr (Uniformity.sum_coherent (thick Ω) (scalars Ω) (atlas Ω)
    ((coherent_iff_oka _).mp hM) G (fun i ↦ (coherent_iff_oka _).mp (hG i)))

theorem finite_sum (hM : Coherent M) (G : T → M.Submodule)
    (hG : ∀ i, Coherent (G i).toSheafOfModules) (hK : IsCompact K) :
    ∃ (F : Finset T) (U : Opens Ω), K ⊆ U ∧
      AgreeOn (⨆ t, G t) (⨆ i : F, G i.val) U := by
  let _ : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  exact Uniformity.finite_sum (thick Ω) (scalars Ω) (atlas Ω)
    ((coherent_iff_oka _).mp hM) G (fun i ↦ (coherent_iff_oka _).mp (hG i)) hK

theorem directed [Nonempty T] (hM : Coherent M) (G : T → M.Submodule)
    (hG : ∀ i, Coherent (G i).toSheafOfModules)
    (h : Directed (· ≤ ·) G) (hK : IsCompact K) :
    ∃ (i : T) (U : Opens Ω), K ⊆ U ∧ ∀ j, G i ≤ G j → AgreeOn (⨆ t, G t) (G j) U := by
  let _ : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  exact Uniformity.stationary (thick Ω) (scalars Ω) (atlas Ω)
    ((coherent_iff_oka _).mp hM) G (fun i ↦ (coherent_iff_oka _).mp (hG i)) h hK

theorem chain (hM : Coherent M) (G : ℕ → M.Submodule)
    (hG : ∀ i, Coherent (G i).toSheafOfModules) (h : Monotone G) (hK : IsCompact K) :
    ∃ (i : ℕ) (U : Opens Ω), K ⊆ U ∧ ∀ j ≥ i, AgreeOn (G j) (G i) U := by
  obtain ⟨i,U,hU,e⟩ := directed hM G hG h.directed_le hK
  exact ⟨i,U,hU,fun j hj W w ↦ (e j (h hj) W w).symm.trans (e i le_rfl W w)⟩

end Strong

/-- ANNS v1.2, Theorem III.1.44, pp.392–395. Values at index zero are unrestricted. -/
theorem theorem_1_44 (hM : Coherent M) (G : ℕ → M.Submodule)
    (hG : ∀ i ≥ 1, Coherent (G i).toSheafOfModules)
    (h : MonotoneOn G (Set.Ici 1)) (hK : IsCompact K) :
    ∃ (U : Opens Ω) (i : ℕ), K ⊆ U ∧ 1 ≤ i ∧
      ∀ j ≥ i, AgreeOn (G j) (G i) U := by
  have h' : Monotone (fun i ↦ G (i + 1)) :=
    fun i j hij ↦ h (Nat.succ_pos i) (Nat.succ_pos j) (Nat.succ_le_succ hij)
  obtain ⟨i,U,hU,e⟩ := Strong.chain hM _ (fun k ↦ hG (k+1) (Nat.succ_pos _)) h' hK
  refine ⟨U,i+1,hU,Nat.succ_pos _,fun j hj ↦ ?_⟩
  cases j with
  | zero => omega
  | succ j => exact e j (Nat.le_of_succ_le_succ hj)

theorem theorem_1_44_ideal (J : ℕ → analyticIdeal Ω)
    (hJ : ∀ i ≥ 1, Coherent (J i).toSheafOfModules)
    (h : MonotoneOn J (Set.Ici 1)) (hK : IsCompact K) :
    ∃ (U : Opens Ω) (i : ℕ), K ⊆ U ∧ 1 ≤ i ∧
      ∀ j ≥ i, AgreeOn (J j) (J i) U :=
  theorem_1_44 (theorem_1_41 n Ω) J hJ h hK

end ANNS.ChapterIII
