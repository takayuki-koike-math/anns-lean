module

public import ANNS.ChapterI.NativeOpenDifferential
public import ANNS.ChapterI.NativeOpenPrimalGluing
public import ANNS.ChapterI.FlatPrimalDeRham
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # The actual nontrivial flat-bundle de Rham complex on every open

The cocycle constructs the connection; its square-zero identity follows from
the actual local exterior derivative. The restriction maps are morphisms of
mathlib cochain complexes, with genuine restriction as each component.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeOpenFlat
open BundleConnection.Primal

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

def d (U : Opens M) (p : ℕ) : Open.Space A U p →ₗ[ℂ] Open.Space A U (p+1) :=
  Open.d A (c.nativePrimalConnection hc A) U p

theorem d_square (U : Opens M) (p : ℕ) (α : Open.Space A U p) :
    d c hc A U (p+1) (d c hc A U p α)=0 := by
  apply Open.coordinate_ext A U
  intro j y hy
  change coordinate A (Open.d A (c.nativePrimalConnection hc A) U (p+1)
    (Open.d A (c.nativePrimalConnection hc A) U p α)).val j y=(coordinateLM A j 0) y
  rw [map_zero,Open.d_coordinate A (c.nativePrimalConnection hc A) U _ j hy,c.nativePrimal_localD hc A]
  have heq : coordinate A (Open.d A (c.nativePrimalConnection hc A) U p α).val j =ᶠ[𝓝 y]
      extDeriv (coordinate A α.val j) := by
    filter_upwards [(Open.domain A U j).isOpen.mem_nhds hy] with z hz
    rw [Open.d_coordinate A (c.nativePrimalConnection hc A) U α j hz,c.nativePrimal_localD hc A]
  rw [heq.extDeriv_eq]
  exact extDeriv_extDeriv_apply ((α.property.1 j).contDiffAt
    ((Open.domain A U j).isOpen.mem_nhds hy)) (by simp)

def complex (U : Opens M) : CochainComplex (ModuleCat ℂ) ℕ :=
  CochainComplex.of (fun p ↦ ModuleCat.of ℂ (Open.Space A U p))
    (fun p ↦ ModuleCat.ofHom (d c hc A U p)) (fun p ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact d_square c hc A U p)

def restrictionMap (U V : Opens M) (h : U ≤ V) : complex c hc A V ⟶ complex c hc A U :=
  CochainComplex.ofHom (fun _ ↦ ModuleCat.ofHom (Open.restriction A U V h)) (fun p ↦ by
    simp only [complex,CochainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    exact (Open.restriction_d A (c.nativePrimalConnection hc A) U V h α).symm)

def pairD (U V : Opens M) (p : ℕ) : (Open.Space A U p × Open.Space A V p) →ₗ[ℂ]
    Open.Space A U (p+1) × Open.Space A V (p+1) := (d c hc A U p).prodMap (d c hc A V p)

def pairComplex (U V : Opens M) : CochainComplex (ModuleCat ℂ) ℕ :=
  CochainComplex.of (fun p ↦ ModuleCat.of ℂ (Open.Space A U p × Open.Space A V p))
    (fun p ↦ ModuleCat.ofHom (pairD c hc A U V p)) (fun p ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro α
      exact Prod.ext (d_square c hc A U p α.1) (d_square c hc A V p α.2))

theorem diagonal_d (U V : Opens M) (p : ℕ) (α : Open.Space A (U ⊔ V) p) :
    pairD c hc A U V p (Open.diagonal A U V p α)=
      Open.diagonal A U V (p+1) (d c hc A (U ⊔ V) p α) := by
  apply Prod.ext
  · exact (Open.restriction_d A (c.nativePrimalConnection hc A) U (U ⊔ V) le_sup_left α).symm
  · exact (Open.restriction_d A (c.nativePrimalConnection hc A) V (U ⊔ V) le_sup_right α).symm

theorem difference_d (U V : Opens M) (p : ℕ) (α : Open.Space A U p × Open.Space A V p) :
    d c hc A (U ⊓ V) p (Open.difference A U V p α)=
      Open.difference A U V (p+1) (pairD c hc A U V p α) := by
  change Open.d A (c.nativePrimalConnection hc A) (U ⊓ V) p
    (Open.restriction A (U ⊓ V) U inf_le_left α.1-
      Open.restriction A (U ⊓ V) V inf_le_right α.2)=_
  rw [map_sub,← Open.restriction_d,← Open.restriction_d]
  rfl

def diagonalMap (U V : Opens M) : complex c hc A (U ⊔ V) ⟶ pairComplex c hc A U V :=
  CochainComplex.ofHom (fun p ↦ ModuleCat.ofHom (Open.diagonal A U V p)) (fun p ↦ by
    simp only [complex,pairComplex,CochainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact diagonal_d c hc A U V p)

def differenceMap (U V : Opens M) : pairComplex c hc A U V ⟶ complex c hc A (U ⊓ V) :=
  CochainComplex.ofHom (fun p ↦ ModuleCat.ofHom (Open.difference A U V p)) (fun p ↦ by
    simp only [complex,pairComplex,CochainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact difference_d c hc A U V p)

def shortComplex (U V : Opens M) : ShortComplex (CochainComplex (ModuleCat ℂ) ℕ) :=
  ShortComplex.mk (diagonalMap c hc A U V) (differenceMap c hc A U V) (by
    apply HomologicalComplex.Hom.ext
    funext p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact Open.difference_diagonal A U V)

end ANNS.NativeOpenFlat
