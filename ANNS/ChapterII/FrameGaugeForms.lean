module

public import ANNS.ChapterII.FrameGaugeFrame
public import ANNS.ChapterII.LocalDRPeriods
public import ANNS.ChapterII.LocalDRScalarCompact

/-! # ANNS II.3.65, II.3.73. The global cochain map in the original trivializations and its differential. -/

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


def nativeForms (q : ℕ) :
    BundleConnection.Primal.Forms A q ≃ₗ[ℂ] BundleConnection.Primal.Forms A₀ q :=
  (Open.globalEquiv A q).symm.trans
    ((localForms c hc A g ⊤ q).trans (Open.globalEquiv A₀ q))

omit [T2Space M] in
theorem nativeForms_d (q : ℕ) (a : BundleConnection.Primal.Forms A q) :
    nativeForms c hc A g (q+1) (FlatPrimalDeRham.d c hc A q a) =
      FlatPrimalDeRham.d c₀ hc₀ A₀ q (nativeForms c hc A g q a) := by
  obtain ⟨b,rfl⟩ := (Open.globalEquiv A q).surjective a
  have e : Open.globalEquiv A (q+1) (NativeOpenFlat.d c hc A ⊤ q b) =
      FlatPrimalDeRham.d c hc A q (Open.globalEquiv A q b) :=
    Open.globalEquiv_d A (c.nativePrimalConnection hc A) b
  rw [← e]
  simp only [nativeForms,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,localForms_d]
  exact Open.globalEquiv_d A₀ ((cocycle M 1).nativePrimalConnection hc₀ A₀) (localForms c hc A g ⊤ q b)

omit [T2Space M] in
theorem nativeForms_apply (q : ℕ) (a : BundleConnection.Primal.Forms A q) (x : M)
    (v : Fin q → TangentSpace 𝓘(ℝ,E) x) :
    (nativeForms c hc A g q a).val x v = g.nativeEquiv hc x (a.val x v) :=
  localForms_apply c hc A g ⊤ q ((Open.globalEquiv A q).symm a) x v

def scalarForms (q : ℕ) :
    BundleConnection.Primal.Forms A q ≃ₗ[ℂ] ManifoldDeRham.Space D q :=
  (nativeForms c hc A g q).trans (scalarFormsEquiv c₀ hc₀ A₀ ht₀ D q)

omit [T2Space M] in
theorem scalarForms_d (q : ℕ) (a : BundleConnection.Primal.Forms A q) :
    scalarForms c hc A g D (q+1) (FlatPrimalDeRham.d c hc A q a) =
      ManifoldDeRham.d D q (scalarForms c hc A g D q a) := by
  rw [scalarForms,scalarForms, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    nativeForms_d, scalarFormsEquiv_d]

omit [T2Space M] in
theorem scalarForms_apply (q : ℕ) (a : BundleConnection.Primal.Forms A q)
    (x : M) (v : Fin q → TangentSpace 𝓘(ℝ,E) x) :
    ManifoldSimplexCurrents.scalarForm D (scalarForms c hc A g D q a) x v =
      g.nativeEquiv hc x (a.val x v) 0 := by
  have e := congrFun (scalarForm_toScalarForm c₀ hc₀ A₀ ht₀ D (nativeForms c hc A g q a)) x
  exact (congrArg (fun η ↦ η v) e).trans
    (congrFun (nativeForms_apply c hc A g q a x v) 0)

def scalarH (q : ℕ) : FlatPrimalDeRham.Cohomology c hc A q ≃ₗ[ℂ]
    ManifoldDeRham.Cohomology D q :=
  NonnegativeCohomology.cohomologyEquiv (FlatPrimalDeRham.d c hc A) (FlatPrimalDeRham.d_square c hc A)
    (ManifoldDeRham.d D) (ManifoldDeRham.d_square D) (scalarForms c hc A g D)
    (scalarForms_d c hc A g D) q

end ANNS.ChapterII.LocalDeRham.Gauge
