module

public import ANNS.ChapterI.NativeIdentitySimplexPeriods
public import ANNS.ChapterI.NativeOpenConnectionLocality

/-! # Actual periods of open-domain native scalar forms

The proved compact-neighborhood extension is used only to evaluate the
existing current. The value agrees with every global form equal to the
local form on the simplex image. Stokes follows from the proved locality
of the actual connection and the global integration formula.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold BigOperators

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
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))) {p : ℕ}

def openSimplexPeriod (U : Opens M) (σ : Simplex E M p) (hσ : ∀ x,σ.val x ∈ U) :
    Primal.Open.Space A U p →ₗ[ℂ] ℂ :=
  (simplexPeriod c hc A ht D σ).comp
    (Primal.Open.compactExtension A U (imageCompact σ) (imageCompact_subset σ U hσ) p)

theorem openSimplexPeriod_eq_global (U : Opens M) (σ : Simplex E M p) (hσ : ∀ x,σ.val x ∈ U)
    (α : Primal.Open.Space A U p) (β : Primal.Forms A p)
    (h : ∀ x : SimplexCurrents.simplex p,α.val (σ.val x)=β.val (σ.val x)) :
    openSimplexPeriod c hc A ht D U σ hσ α=simplexPeriod c hc A ht D σ β := by
  apply simplexPeriod_congr c hc A ht D σ
  intro x
  rw [Primal.Open.compactExtension_on A U (imageCompact σ) (imageCompact_subset σ U hσ) p α (mem_imageCompact σ x)]
  exact h x

theorem openSimplexPeriod_congr (U V : Opens M) (σ : Simplex E M p)
    (hU : ∀ x,σ.val x ∈ U) (hV : ∀ x,σ.val x ∈ V)
    (α : Primal.Open.Space A U p) (β : Primal.Open.Space A V p)
    (h : ∀ x : SimplexCurrents.simplex p,α.val (σ.val x)=β.val (σ.val x)) :
    openSimplexPeriod c hc A ht D U σ hU α=openSimplexPeriod c hc A ht D V σ hV β := by
  apply simplexPeriod_congr c hc A ht D σ
  intro x
  rw [Primal.Open.compactExtension_on A U (imageCompact σ) (imageCompact_subset σ U hU) p α (mem_imageCompact σ x),
    Primal.Open.compactExtension_on A V (imageCompact σ) (imageCompact_subset σ V hV) p β (mem_imageCompact σ x)]
  exact h x

theorem openSimplexPeriod_stokes (U : Opens M) (σ : Simplex E M (p+1))
    (hσ : ∀ x,σ.val x ∈ U) (α : Primal.Open.Space A U p) :
    openSimplexPeriod c hc A ht D U σ hσ (NativeOpenFlat.d c hc A U p α)=
      ∑ i : Fin (p+2),(-1 : ℤ)^i.val • openSimplexPeriod c hc A ht D U (face σ i)
        (fun x ↦ hσ ⟨SimplexCurrents.face p i x.val,SimplexCurrents.face_mem p i x.property⟩) α := by
  let β := Primal.Open.compactExtension A U (imageCompact σ) (imageCompact_subset σ U hσ) p α
  have he : openSimplexPeriod c hc A ht D U σ hσ (NativeOpenFlat.d c hc A U p α)=
      simplexPeriod c hc A ht D σ (FlatPrimalDeRham.d c hc A p β) := by
    apply openSimplexPeriod_eq_global
    intro x
    exact (Primal.Open.compactExtension_d A (c.nativePrimalConnection hc A) U (imageCompact σ)
      (imageCompact_subset σ U hσ) α (mem_imageCompact σ x)).symm
  rw [he,simplexPeriod_stokes]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun z : ℂ ↦ (-1 : ℤ)^i.val • z)
  symm
  apply openSimplexPeriod_eq_global
  intro x
  exact (Primal.Open.compactExtension_on A U (imageCompact σ) (imageCompact_subset σ U hσ)
    p α (face_mem_imageCompact σ i x)).symm

end ANNS.NativeIdentityFlat
