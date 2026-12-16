module

public import ANNS.ChapterII.FrameGaugeForms

/-! # ANNS II.3.65, II.3.73. The very same flat frame preserves the support of each representative. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Gauge

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B]
    [DistribMulAction B (Fin 1 → ℂ)] [SMulCommClass B ℂ (Fin 1 → ℂ)]
    [ContinuousSMul B (Fin 1 → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc)) (g : c.LocalFlatGauge ⊤)

open NativeIdentityCanonical NativeIdentityFlat Bundle
local notation "c₀" => cocycle M 1
local notation "hc₀" => flat M 1
local notation "A₀" => NativeIdentityCanonical.atlas M 1 E
local notation "ht₀" => transitions M 1

variable (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

variable (L : CompactExhaustion M)

omit [T2Space M] in
theorem zero_iff (q : ℕ) (a : BundleConnection.Primal.Forms A q) (x : M) :
    (nativeForms c hc A g q a).val x = 0 ↔ a.val x = 0 := by
  constructor
  · intro h
    apply ContinuousAlternatingMap.ext
    intro v
    apply (g.nativeEquiv (F := Fin 1 → ℂ) hc x).injective
    rw [← nativeForms_apply, h]
    exact (map_zero (g.nativeEquiv (F := Fin 1 → ℂ) hc x)).symm
  · intro h
    apply ContinuousAlternatingMap.ext
    intro v
    rw [nativeForms_apply,h]
    exact map_zero (g.nativeEquiv (F := Fin 1 → ℂ) hc x)

theorem compact_iff (q : ℕ) (a : BundleConnection.Primal.Forms A q) :
    scalarForms c hc A g D q a ∈ (D.formCover (Fin q)).compactSections ↔
      a ∈ Forms.compact A q := by
  rw [scalarForms,LinearEquiv.trans_apply,scalar_compact_iff,Forms.mem_compact,Forms.mem_compact]
  simp only [Ne,zero_iff]

def compactForms (p : ℕ) :
    Forms.compact A p ≃ₗ[ℂ] ManifoldCompactDeRham.Space D L p where
  toFun η := ⟨scalarForms c hc A g D p η.val,
    (compact_iff c hc A g D p η.val).mpr η.property⟩
  invFun f := ⟨(scalarForms c hc A g D p).symm f.val,by
    rw [← compact_iff c hc A g D,LinearEquiv.apply_symm_apply]
    exact f.property⟩
  left_inv _ := Subtype.ext (LinearEquiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (LinearEquiv.apply_symm_apply _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem compactForms_d (p : ℕ) (η : Forms.compact A p) :
    compactForms c hc A g D L (p+1) (compactD c hc A p η) =
      ManifoldCompactDeRham.d D L p (compactForms c hc A g D L p η) := by
  apply Subtype.ext
  change scalarForms c hc A g D (p+1) (compactD c hc A p η).val =
    ManifoldDeRham.d D p (scalarForms c hc A g D p η.val)
  rw [compactD_val,scalarForms_d]

def compactH (q : ℕ) : CompactDeRham c hc A q ≃ₗ[ℂ]
    ManifoldCompactDeRham.Cohomology D L q :=
  @NonnegativeCohomology.cohomologyEquiv
    (fun p ↦ ↥(Forms.compact A p)) (fun p ↦ ManifoldCompactDeRham.Space D L p)
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
    (compactD c hc A) (compactD_square c hc A)
    (ManifoldCompactDeRham.d D L) (ManifoldCompactDeRham.d_square D L)
    (compactForms c hc A g D L) (compactForms_d c hc A g D L) q

end ANNS.ChapterII.LocalDeRham.Gauge
