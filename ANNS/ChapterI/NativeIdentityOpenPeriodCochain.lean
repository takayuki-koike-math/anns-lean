module

public import ANNS.ChapterI.NativeIdentityOpenPeriods
public import ANNS.ChapterI.SimplicialOpenPresheaf

/-! # The actual open-domain period cochain and its restriction identity

Stokes is the literal simplicial coboundary formula. Restriction is
evaluation on the same actual smooth simplex and the same local form.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function CategoryTheory Bundle TopologicalSpace
open scoped ContDiff Manifold Simplicial BigOperators

namespace ANNS.NativeIdentityFlat
open BundleConnection SmoothSingular

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    [DistribMulAction G (Fin 1 → ℂ)] [SMulCommClass G ℂ (Fin 1 → ℂ)]
    [ContinuousSMul G (Fin 1 → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))
    (ht : ∀ i j x,x ∈ c.U i → x ∈ c.U j → c.transition i j x=1)
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

theorem openSimplexPeriod_simplex_congr (U : Opens M) {p : ℕ} (σ τ : Simplex E M p)
    (hσ : ∀ x,σ.val x ∈ U) (hτ : ∀ x,τ.val x ∈ U) (hστ : σ=τ)
    (α : Primal.Open.Space A U p) :
    openSimplexPeriod c hc A ht D U σ hσ α=openSimplexPeriod c hc A ht D U τ hτ α := by
  subst τ
  rfl

def openPeriodCochain (U : Opens M) (p : ℕ) : Primal.Open.Space A U p →ₗ[ℂ]
    SimplicialCochains.Cochain (subsetSimplicial E M (U : Set M)) ℂ p where
  toFun α s := openSimplexPeriod c hc A ht D U (simplexOfSubset s) (simplexOfSubset_mem s) α
  map_add' α β := by funext s; exact map_add _ _ _
  map_smul' z α := by funext s; exact map_smul _ _ _

theorem openPeriodCochain_apply (U : Opens M) (p : ℕ) (α : Primal.Open.Space A U p)
    (σ : Simplex E M p) (hσ : ∀ x,σ.val x ∈ U) :
    openPeriodCochain c hc A ht D U p α (toSubset σ hσ)=openSimplexPeriod c hc A ht D U σ hσ α := by
  change openSimplexPeriod c hc A ht D U (simplexOfSubset (toSubset σ hσ)) (simplexOfSubset_mem (toSubset σ hσ)) α=_
  exact openSimplexPeriod_simplex_congr c hc A ht D U _ _ _ _
    (simplexOfSubset_toSubset σ hσ) α

theorem openPeriodCochain_d (U : Opens M) (p : ℕ) (α : Primal.Open.Space A U p) :
    openPeriodCochain c hc A ht D U (p+1) (NativeOpenFlat.d c hc A U p α)=
      SimplicialCochains.differential (subsetSimplicial E M (U : Set M)) ℂ p
        (openPeriodCochain c hc A ht D U p α) := by
  funext s
  rw [SimplicialCochains.differential_apply]
  change openSimplexPeriod c hc A ht D U (simplexOfSubset s) (simplexOfSubset_mem s) (NativeOpenFlat.d c hc A U p α)=_
  rw [openSimplexPeriod_stokes]
  apply Finset.sum_congr rfl
  intro i _
  change (-1 : ℤ)^i.val • openSimplexPeriod c hc A ht D U (face (simplexOfSubset s) i)
    (fun x ↦ simplexOfSubset_mem s ⟨SimplexCurrents.face p i x.val,SimplexCurrents.face_mem p i x.property⟩) α=
    (-1 : ℤ)^i.val • openSimplexPeriod c hc A ht D U
      (simplexOfSubset ((subsetSimplicial E M (U : Set M)).δ i s))
      (simplexOfSubset_mem ((subsetSimplicial E M (U : Set M)).δ i s)) α
  have he : simplexOfSubset ((subsetSimplicial E M (U : Set M)).δ i s)=face (simplexOfSubset s) i :=
    simplexEquiv_symm_face s.val i
  apply congrArg (fun z : ℂ ↦ (-1 : ℤ)^i.val • z)
  exact openSimplexPeriod_simplex_congr c hc A ht D U _ _ _ _ he.symm α

theorem openPeriodCochain_restriction (U V : Opens M) (h : U ≤ V) (p : ℕ)
    (α : Primal.Open.Space A V p) :
    openPeriodCochain c hc A ht D U p (Primal.Open.restriction A U V h α)=
      SimplicialCochains.pullback ℂ (SimplicialOpen.inclusion (subcomplex E M).ι h) p
        (openPeriodCochain c hc A ht D V p α) := by
  funext s
  change openSimplexPeriod c hc A ht D U (simplexOfSubset s) (simplexOfSubset_mem s)
    (Primal.Open.restriction A U V h α)=openSimplexPeriod c hc A ht D V (simplexOfSubset s)
      (fun x ↦ h (simplexOfSubset_mem s x)) α
  apply openSimplexPeriod_congr
  intro x
  exact Primal.Open.restriction_apply A U V h α (simplexOfSubset_mem s x)

def openPeriodCohomology (U : Opens M) (p : ℕ) : NativeOpenFlat.Cohomology c hc A U p →ₗ[ℂ]
    SimplicialCochains.Cohomology (subsetSimplicial E M (U : Set M)) ℂ p :=
  NonnegativeCohomology.cohomologyMap (NativeOpenFlat.d c hc A U) (NativeOpenFlat.d_square c hc A U)
    (SimplicialCochains.differential (subsetSimplicial E M (U : Set M)) ℂ)
    (SimplicialCochains.differential_square (subsetSimplicial E M (U : Set M)) ℂ)
    (openPeriodCochain c hc A ht D U) (openPeriodCochain_d c hc A ht D U) p

end ANNS.NativeIdentityFlat
