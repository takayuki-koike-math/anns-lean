module

public import ANNS.ChapterII.TopologicalComparisonFlat
public import ANNS.ChapterII.CechLerayComparison
public import ANNS.ChapterII.CechGlobalComparison

/-! # ANNS II.3.83. All degrees for a flat bundle on an adapted good cover -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open CategoryTheory TopologicalSpace Opposite
open scoped ContDiff Manifold

namespace ANNS.ChapterII.OrderedCech.Parallel
open BundleConnection.Primal NativeCechForms NativeCechFlat

variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {ι : Type} (U : ι → Opens M)

open Comparison

abbrev Z (n : ℕ) := ANNS.NonnegativeCohomology.cycles (parallelCoboundary c hc A U) n

abbrev D (n : ℕ) := ANNS.NonnegativeCohomology.boundaries (parallelCoboundary c hc A U)
  (parallelCoboundary_square c hc A U) n

theorem isClosed (n : ℕ) (a : Z c hc A U n) :
    d (sheaf c hc A) U n (bundleCochains c hc A U n a.val) = 0 := by
  rw [← bundleCochains_d,a.property,map_zero]

def classes (n : ℕ) : Z c hc A U n →+ Hc (sheaf c hc A) U n :=
  AddMonoidHom.mk' (fun a : Z c hc A U n ↦ cl _ (isClosed c hc A U n a))
    (fun a b ↦ (cl_eq_mk _ _ (isClosed c hc A U n (a+b)) _ (map_add (bundleCochains c hc A U n)
      a.val b.val)).trans (cl_add _ _ (isClosed c hc A U n a) (isClosed c hc A U n b)))

theorem zero_iff (n : ℕ) (a : Z c hc A U n) :
    classes c hc A U n a = 0 ↔ a ∈ D c hc A U n := by
  cases n with
  | zero =>
    change _ ↔ a = 0
    constructor
    · intro hz
      have he : bundleCochains c hc A U 0 a.val = 0 :=
        TopologicalComparison.zeroClass (K := complex (sheaf c hc A).obj U)
          (bundleCochains c hc A U 0 a.val) (by
            have hh := isClosed c hc A U 0 a
            unfold Comparison.d at hh
            rw [coboundary_eq] at hh
            exact hh) hz
      exact Subtype.ext ((bundleCochains c hc A U 0).injective (he.trans (map_zero _).symm))
    · rintro rfl
      exact map_zero _
  | succ n =>
    change cl _ (isClosed c hc A U (n+1) a) = 0 ↔ _
    rw [cl_zero_iff]
    constructor
    · rintro ⟨b,hb⟩
      obtain ⟨t,rfl⟩ := (bundleCochains c hc A U n).surjective b
      exact ⟨t,Subtype.ext ((bundleCochains c hc A U (n+1)).injective
        ((bundleCochains_d c hc A U n t).trans hb))⟩
    · rintro ⟨t,rfl⟩
      exact ⟨bundleCochains c hc A U n t,(bundleCochains_d c hc A U n t).symm⟩

def onClasses (n : ℕ) : ParallelCohomology c hc A U n →+ Hc (sheaf c hc A) U n :=
  QuotientAddGroup.lift (D c hc A U n).toAddSubgroup (classes c hc A U n)
    (fun a ha ↦ (zero_iff c hc A U n a).mpr ha)

def parallelEquiv (n : ℕ) : ParallelCohomology c hc A U n ≃+ Hc (sheaf c hc A) U n :=
  AddEquiv.ofBijective (onClasses c hc A U n) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro z
      obtain ⟨a,rfl⟩ := (D c hc A U n).mkQ_surjective z
      exact fun hz ↦ (Submodule.Quotient.mk_eq_zero _).mpr ((zero_iff c hc A U n a).mp hz)
    · intro z
      obtain ⟨b,hb,rfl⟩ := cl_surj z
      obtain ⟨a,rfl⟩ := (bundleCochains c hc A U n).surjective b
      have ha : parallelCoboundary c hc A U n a = 0 :=
        (bundleCochains c hc A U (n+1)).injective
          ((bundleCochains_d c hc A U n a).trans (hb.trans (map_zero _).symm))
      exact ⟨Submodule.Quotient.mk (show Z c hc A U n from ⟨a,ha⟩),rfl⟩)

variable [T2Space M] [SigmaCompactSpace M]
    (j : ι → A.Index) (hj : ∀ i,(U i : Set M) ⊆ (A.chart (j i)).source)
    (hU : ∀ q (t : Fin (q+1) → ι),(intersection U t : Set M).Nonempty →
      ContractibleSpace (intersection U t))

def example_3_83_good (hu : iSup U = ⊤) (n : ℕ) :
    FlatPrimalDeRham.Cohomology c hc A n ≃+ Hc (sheaf c hc A) U n :=
  (globalDeRhamCechEquiv c hc A U j hj hU hu n).toAddEquiv.trans (parallelEquiv c hc A U n)

def example_3_83_sheaf (hl : Leray (sheaf c hc A) U) (n : ℕ) :
    FlatPrimalDeRham.Cohomology c hc A n ≃+ Hs (sheaf c hc A) n :=
  (example_3_83_good c hc A U j hj hU hl.1 n).trans
    (AddEquiv.ofBijective (kappa _ n hl.1) (leray_bijective hl n))

def example_3_83_global (hl : Leray (sheaf c hc A) U) (n : ℕ) :
    FlatPrimalDeRham.Cohomology c hc A n ≃+ Global (sheaf c hc A) n := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  exact (example_3_83_sheaf c hc A U j hj hU hl n).trans
    (AddEquiv.ofBijective (globalMap (sheaf c hc A) n).hom (global_bijective _ n)).symm

end ANNS.ChapterII.OrderedCech.Parallel
