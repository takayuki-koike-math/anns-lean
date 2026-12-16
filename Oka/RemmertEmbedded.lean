module

public import Oka.Remmert
public import Oka.EmbeddedEquations
public import Oka.GrauertEmbedded

/-! Concrete proper mapping theorems for embedded analytic subsets and manifolds. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]



variable {S : Set V} {T : Set W} {u : S → T}

theorem remmert_subsets (hs : ∀ p ∈ S, Second.AnalyticSetAt S p)
    (ht : ∀ p ∈ T, Second.AnalyticSetAt T p) (h : OnSets u) (hu : IsProperMap u)
    {F : Set S} (k : ∀ p ∈ S, Second.AnalyticSetAt (Subtype.val '' F) p) :
    ∀ p ∈ T, Second.AnalyticSetAt (Subtype.val '' (u '' F)) p := by
  let _ := (Stein.locallyClosed hs).locallyCompactSpace
  let _ := (Stein.locallyClosed ht).locallyCompactSpace
  have hF := (analytic_iff_ambient (E := F) (subspace_presentation hs)).mpr
    (fun x => k x x.property)
  have he := remmert_local (setMap hs ht h hu.continuous)
    (embeddings (subspace_presentation hs)) (embeddings (subspace_presentation ht)) hu hF
  exact fun p hp => (analytic_iff_ambient (subspace_presentation ht)).mp he ⟨p,hp⟩

theorem remmert_subsets_range (hs : ∀ p ∈ S, Second.AnalyticSetAt S p)
    (ht : ∀ p ∈ T, Second.AnalyticSetAt T p) (h : OnSets u) (hu : IsProperMap u) :
    ∀ p ∈ T, Second.AnalyticSetAt (range (fun x => (u x).val)) p := by
  let _ := (Stein.locallyClosed hs).locallyCompactSpace
  let _ := (Stein.locallyClosed ht).locallyCompactSpace
  have hh := remmert_range (setMap hs ht h hu.continuous)
    (embeddings (subspace_presentation hs)).atlas (embeddings (subspace_presentation ht)).atlas hu
  have he : (Subtype.val '' range u : Set W) = range (fun x => (u x).val) :=
    Set.range_comp Subtype.val u |>.symm
  rw [← he]
  exact fun p hp => (analytic_iff_ambient (subspace_presentation ht)).mp hh ⟨p,hp⟩

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
variable {d n : ℕ} [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℂ,Fin d → ℂ) ∞ X]
variable [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ,Fin n → ℂ) ∞ Y]
variable {D : Opens X} {L : Opens Y} [SecondCountableTopology D] [SecondCountableTopology L]
variable {v : D → L}

theorem remmert_manifold (hv : ContMDiff 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ,Fin n → ℂ) ∞ v)
    (hf : IsProperMap v) {F : Set D} (h : AnalyticSubset (manifold (Fin d → ℂ) D) F) :
    AnalyticSubset (manifold (Fin n → ℂ) L) (v '' F) := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) L
  exact remmert (manifoldMap hv) (manifold_atlas D) (manifold_atlas L) hf h

end

end Oka.Grauert
