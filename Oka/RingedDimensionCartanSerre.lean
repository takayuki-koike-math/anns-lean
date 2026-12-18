module

public import Oka.RingedDimensionCompact
public import Oka.RingedDimensionCompactBound

/-! Uniform Cartan–Serre theorem over all coherent modules supported on a fixed compact set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing AnalyticDimension
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c) (m : ComplexMap σ d c)
variable {M L : SheafOfModules.{0} R} {N : SheafOfModules.{0} S}
variable {x : X} {y : Y} {E : Set X} {F : Set Y} {q n k : ℕ}

open Serre

include a

theorem cartan_serre_on (e : IsCompact E)
    (s : E.Pairwise (fun x z => Disjoint (𝓝 x) (𝓝 z))) :
    ∃ n : ℕ, ∀ {M : SheafOfModules.{0} R}, moduleSupport M ⊆ E → Coherent R M →
      ∀ q : ℕ, (let _ := complexModule d M q; FiniteDimensional ℂ (((SheafOfModules.toSheaf R).obj M).H q)) ∧
        (n < q → Subsingleton (((SheafOfModules.toSheaf R).obj M).H q)) := by
  obtain ⟨n,k⟩ := a.compact_support_dim e
  refine ⟨n,?_⟩
  intro M i m q
  have r : IsCompact (moduleSupport M) := by
    have t := e.inter_left (support_closed M)
    rwa [inter_eq_left.mpr i] at t
  have v : (moduleSupport M).Pairwise (fun x z => Disjoint (𝓝 x) (𝓝 z)) :=
    fun _ hx _ hz l => s (i hx) (i hz) l
  exact ⟨a.cartan_serre r v m q,a.compact_vanishing r v m (k i m)⟩

theorem cartan_serre_compact [T2Space X] [CompactSpace X] :
    ∃ n : ℕ, ∀ {M : SheafOfModules.{0} R}, Coherent R M → ∀ q : ℕ,
      (let _ := complexModule d M q; FiniteDimensional ℂ (((SheafOfModules.toSheaf R).obj M).H q)) ∧
      (n < q → Subsingleton (((SheafOfModules.toSheaf R).obj M).H q)) := by
  obtain ⟨n,k⟩ := a.cartan_serre_on isCompact_univ
    (fun _ _ _ _ e => disjoint_nhds_nhds.mpr e)
  exact ⟨n,fun {M} t => k (subset_univ _) t⟩
end Oka.Grauert.Ringed.IsComplexSpace
