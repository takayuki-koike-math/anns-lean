module

public import ANNS.ChapterI.BundleOpenConnection
public import ANNS.ChapterI.BundleOpenSplitting
public import ANNS.ChapterI.NonnegativeCohomologyHomology
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # I.8.49: compact-support Mayer-Vietoris on actual native bundle tests

The actual connection on compactly supported dual-bundle forms gives the
complexes. Continuous zero-extension maps commute with this connection;
the automatically constructed smooth partition splitting proves degreewise
exactness. This is the compact-support sequence needed for I.8.53, without
assuming its exactness or any duality theorem.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeOpenCompact
open BundleConnection

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    (Γ : Atlas A) (hΓ : ParallelFrames A Γ)

local instance (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance


local instance (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance

def d (U : Opens M) (p : ℕ) : OpenTests A U p →ₗ[ℂ] OpenTests A U (p+1) :=
  (openTestD A Γ U p).toLinearMap

include hΓ in
theorem d_square (U : Opens M) (p : ℕ) (f : OpenTests A U p) :
    d A Γ U (p+1) (d A Γ U p f)=0 := openTestD_square A Γ hΓ U p f

def complex (U : Opens M) : CochainComplex (ModuleCat ℂ) ℕ :=
  NonnegativeCohomology.complex (d A Γ U) (d_square A Γ hΓ U)

abbrev Cohomology (U : Opens M) (p : ℕ) :=
  NonnegativeCohomology.Cohomology (d A Γ U) (d_square A Γ hΓ U) p

def homologyEquiv (U : Opens M) (p : ℕ) :
    (complex A Γ hΓ U).homology p ≃ₗ[ℂ] Cohomology A Γ hΓ U p :=
  NonnegativeCohomology.homologyEquiv (d A Γ U) (d_square A Γ hΓ U) p

def pairD (U V : Opens M) (p : ℕ) : (OpenTests A U p × OpenTests A V p) →ₗ[ℂ]
    OpenTests A U (p+1) × OpenTests A V (p+1) :=
  (d A Γ U p).prodMap (d A Γ V p)

def pairComplex (U V : Opens M) : CochainComplex (ModuleCat ℂ) ℕ :=
  CochainComplex.of (fun p ↦ ModuleCat.of ℂ (OpenTests A U p × OpenTests A V p))
    (fun p ↦ ModuleCat.ofHom (pairD A Γ U V p)) (fun p ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro f
      exact Prod.ext (d_square A Γ hΓ U p f.1) (d_square A Γ hΓ V p f.2))

def diagonal (U V : Opens M) (p : ℕ) := BundleOpenSplitting.antiDiagonal (A.formCover (Fin p)) U V
def sum (U V : Opens M) (p : ℕ) := BundleOpenSplitting.sum (A.formCover (Fin p)) U V

theorem diagonal_d (U V : Opens M) (p : ℕ) (f : OpenTests A (U ⊓ V) p) :
    diagonal A U V (p+1) (d A Γ (U ⊓ V) p f)=pairD A Γ U V p (diagonal A U V p f) := by
  apply Prod.ext
  · exact (openTestD_inclusion A Γ (U ⊓ V) U inf_le_left p f).symm
  · change -((A.formCover (Fin (p+1))).openInclusion (U ⊓ V) V inf_le_right
      (openTestD A Γ (U ⊓ V) p f))=
        openTestD A Γ V p (-((A.formCover (Fin p)).openInclusion (U ⊓ V) V inf_le_right f))
    rw [map_neg,openTestD_inclusion]

theorem sum_d (U V : Opens M) (p : ℕ) (f : OpenTests A U p × OpenTests A V p) :
    sum A U V (p+1) (pairD A Γ U V p f)=d A Γ (U ⊔ V) p (sum A U V p f) := by
  change _=openTestD A Γ (U ⊔ V) p
    ((A.formCover (Fin p)).openInclusion U (U ⊔ V) le_sup_left f.1+
      (A.formCover (Fin p)).openInclusion V (U ⊔ V) le_sup_right f.2)
  rw [map_add,openTestD_inclusion,openTestD_inclusion]
  rfl

def diagonalMap (U V : Opens M) : complex A Γ hΓ (U ⊓ V) ⟶ pairComplex A Γ hΓ U V :=
  CochainComplex.ofHom (fun p ↦ ModuleCat.ofHom (diagonal A U V p).toLinearMap) (fun p ↦ by
    simp only [complex,NonnegativeCohomology.complex,pairComplex,CochainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    exact (diagonal_d A Γ U V p f).symm)

def sumMap (U V : Opens M) : pairComplex A Γ hΓ U V ⟶ complex A Γ hΓ (U ⊔ V) :=
  CochainComplex.ofHom (fun p ↦ ModuleCat.ofHom (sum A U V p).toLinearMap) (fun p ↦ by
    simp only [complex,NonnegativeCohomology.complex,pairComplex,CochainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    exact (sum_d A Γ U V p f).symm)

def shortComplex (U V : Opens M) : ShortComplex (CochainComplex (ModuleCat ℂ) ℕ) :=
  ShortComplex.mk (diagonalMap A Γ hΓ U V) (sumMap A Γ hΓ U V) (by
    apply HomologicalComplex.Hom.ext
    funext p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact BundleOpenSplitting.sum_antiDiagonal (A.formCover (Fin p)) U V)

variable [SigmaCompactSpace M]

theorem shortComplex_shortExact (U V : Opens M) : (shortComplex A Γ hΓ U V).ShortExact := by
  let P := ManifoldOpenPartitions.partition (E := E) U V
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro p
  let C := A.formCover (Fin p)
  refine { exact := ?_,mono_f := ?_,epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro f hf
    change sum A U V p f=0 at hf
    refine ⟨BundleOpenSplitting.retract C U V P f,?_⟩
    change diagonal A U V p (BundleOpenSplitting.retract C U V P f)=f
    have he := BundleOpenSplitting.decomposition C U V P f
    change diagonal A U V p _+BundleOpenSplitting.split C U V P (sum A U V p f)=f at he
    simpa only [hf,map_zero,add_zero] using he
  · apply (ModuleCat.mono_iff_injective _).mpr
    exact (show LeftInverse (BundleOpenSplitting.retract C U V P) (diagonal A U V p) from
      BundleOpenSplitting.retract_antiDiagonal C U V P).injective
  · apply (ModuleCat.epi_iff_surjective _).mpr
    exact (show RightInverse (BundleOpenSplitting.split C U V P) (sum A U V p) from
      BundleOpenSplitting.sum_split C U V P).surjective

end ANNS.NativeOpenCompact
