module

public import Oka.ThirdInduction
public import Oka.WeakCriterion
public import Oka.SecondCoherence

/-! Oka's third coherence theorem for the sheaf of weakly holomorphic functions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.AnalyticSheaf
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

open Third Second

/-- Sections on the regular locus, locally bounded also along the singular locus,
viewed as a module sheaf over the ambient domain. -/
abbrev weakHolomorphicSheaf (D : Opens E) (Z : Set D) :=
  weakSheaf E D (smooth (ambientSubset D Z))

theorem weak_coherent_of_local_equations (D : Opens E) (Z : Set D)
    (h : ∀ p : D, AnalyticSetAt (ambientSubset D Z) p.val) :
    Coherent (structureSheaf (E := E) D) (weakHolomorphicSheaf D Z) :=
  weakSheaf_coherent E _ _ (fun p hp => chart_criterion_flat (okaIII (h ⟨p,hp⟩)))

theorem ambient_analytic (D : Opens E) (Z : Set D)
    (hclosed : IsClosed Z) (hZ : LocallyAnalytic (E := E) D Z) (p : D) :
    AnalyticSetAt (ambientSubset D Z) p.val := by
  by_cases hp : p ∈ Z
  · obtain ⟨V,hV,hpV,hVD,n,f,hf,he⟩ := hZ p hp
    refine ⟨n,f,fun i => (holomorphic_iff_analytic hV).mp (hf i) _ hpV,?_⟩
    filter_upwards [hV.mem_nhds hpV] with z hz
    exact (ambient_mem D Z ⟨z,hVD hz⟩).trans (he ⟨z,hVD hz⟩ hz)
  · have hU : IsOpen (ambientSubset D Zᶜ) :=
      D.isOpen.isOpenMap_subtypeVal _ hclosed.isOpen_compl
    apply analytic_congr (analytic_empty _)
    filter_upwards [hU.mem_nhds ⟨p,hp,rfl⟩] with z hz
    obtain ⟨q,hq,rfl⟩ := hz
    rw [ambient_mem]
    simp [show q ∉ Z from hq]

theorem weakHolomorphicSheaf_coherent (D : Opens E) (Z : Set D)
    (hclosed : IsClosed Z) (hZ : LocallyAnalytic (E := E) D Z) :
    Coherent (structureSheaf (E := E) D) (weakHolomorphicSheaf D Z) :=
  weak_coherent_of_local_equations _ _ (ambient_analytic D Z hclosed hZ)

/-- Oka III for arbitrary closed analytic subsets of open sets of ℂⁿ. -/
theorem oka_third (n : ℕ) (D : Opens (Fin n → ℂ)) (Z : Set D)
    (hclosed : IsClosed Z) (hZ : LocallyAnalytic (E := Fin n → ℂ) D Z) :
    Coherent (structureSheaf (E := Fin n → ℂ) D) (weakHolomorphicSheaf D Z) :=
  weakHolomorphicSheaf_coherent D Z hclosed hZ

theorem weak_coherent_of_equations (D : Opens E) {ι : Type} [Fintype ι]
    (f : ι → E → ℂ) (hf : ∀ i, AnalyticOnNhd ℂ (f i) D) :
    Coherent (structureSheaf (E := E) D)
      (weakHolomorphicSheaf D {x : D | ∀ i, f i x.val = 0}) := by
  apply weak_coherent_of_local_equations
  intro p
  let e := Fintype.equivFin ι
  refine ⟨_,fun i => f (e.symm i),fun _ => hf _ p.val p.property,?_⟩
  filter_upwards [D.isOpen.mem_nhds p.property] with z hz
  exact (ambient_mem D _ ⟨z,hz⟩).trans
    ⟨fun h j => h _, fun h i => by simpa using h (e i)⟩

end Oka.AnalyticSheaf
