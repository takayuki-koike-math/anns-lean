module

public import ANNS.ChapterII.PrimitiveOrdinary
public import ANNS.ChapterII.GoodDegreeHurewicz
public import ANNS.ChapterII.GoodDegreeIndependence

/-! # ANNS II.3.84. Evaluation on arbitrary integral homology classes and continuous loops, with the closing jump. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Primitive

open OrderedCech.TopologicalComparison OrderedCech.Comparison
open OrderedCech.TopologicalComparison.DegreeOne
open SmoothSingular Bundle NativeIdentityFlat NativeIdentityCanonical
open scoped ContDiff Manifold Simplicial
attribute [local instance] OrderedCech.has_ext
variable (E : Type) {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] {κ : Type} (U : κ → Opens M)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (hU : Good U) (D : SmoothBundle.AdaptedCenters (E := E)
      (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))) (hu : iSup U = ⊤)


open ANNS.AlgebraicTopology unitInterval

theorem example_3_84_cycle (x : ManifoldDeRham.Cohomology D 1)
    (s : IntegralSingularHomology M 1) :
    evalSingular M ℂ 1 (ordinaryPeriodCohomology D 1 x) s =
      evalSingular M ℂ 1 (proposition_3_81_good hu hU ℂ 1
        (example_3_84_global E U hU D hu x)) s := by
  rw [example_3_84_singular E U hU D hu]

/-- With the ANNS convention fᵢ − fⱼ the last jump is from the last chart
to the first chart. The same chart need not be used at both endpoints. -/
theorem example_3_84_loop (x : ManifoldDeRham.Cohomology D 1) (b : A (GX M ℂ) U 1)
    (hb : d (GX M ℂ) U 1 b = 0) (he : example_3_84_global E U hU D hu x = cl b hb)
    {o : M} (γ : Path o o) (n : ℕ) (t : ℕ → I) (j : ℕ → κ)
    (h₀ : t 0 = 0) (h₁ : t (n+1) = 1) (ht : ∀ k ≤ n, t k ≤ t (k+1))
    (hs : ∀ k ≤ n, Set.MapsTo γ (Set.Icc (t k) (t (k+1))) (U (j k))) :
    evalSingular M ℂ 1 (ordinaryPeriodCohomology D 1 x) (Hurewicz.map o (loopClass γ)).toAdd =
      (∑ k ∈ Finset.range n, entry b (j k) (j (k+1)) (γ (t (k+1)))) +
        entry b (j n) (j 0) o := by
  obtain ⟨c,hc⟩ := DegreeOne.representative (ordinaryPeriodCohomology D 1 x)
  have hd : singularToCech hu hU ℂ 1 (singularClass c) = cl b hb := by
    rw [hc,example_3_84_singular E U hU D hu,he,proposition_3_81_good,LinearEquiv.apply_symm_apply]
  obtain ⟨v,hv,hp⟩ := potentials hu hU b hb c hd
  have e := telescope γ c b t j v hv hp n ht hs
  have ha : o ∈ U (j 0) := by
    have h := hs 0 (Nat.zero_le n) ⟨le_rfl,ht _ (Nat.zero_le n)⟩
    rwa [h₀,γ.source] at h
  have hl : o ∈ U (j n) := by
    have h := hs n le_rfl ⟨ht _ le_rfl,le_rfl⟩
    rwa [h₁,γ.target] at h
  rw [h₀,h₁,Path.subpath_zero_one,
    show pathSimplex (γ.cast γ.source γ.target) = pathSimplex γ from rfl,γ.source,γ.target,
    hv _ _ o hl ha] at e
  rw [eval_loop,← hc,loopValue_class,e,add_comm]

theorem example_3_84_independent {τ : Type} (V : τ → Opens M) (hV : Good V)
    (hv : iSup V = ⊤) (x : ManifoldDeRham.Cohomology D 1) :
    kappa (GX M ℂ) 1 hu (example_3_84_global E U hU D hu x) =
      kappa (GX M ℂ) 1 hv (example_3_84_global E V hV D hv x) := by
  apply (proposition_3_81_one hu hU ℂ).injective
  rw [← example_3_84_derived E U hU D hu,proposition_3_81_one_independent hu hU hv hV,
    ← example_3_84_derived E V hV D hv]

end ANNS.ChapterII.Primitive
