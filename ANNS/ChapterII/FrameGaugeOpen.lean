module

public import ANNS.ChapterII.LocalDRCoefficient
public import ANNS.ChapterII.LocalDRLine
public import ANNS.ChapterI.LocalFlatGaugeScalarDifferential

/-! # ANNS II.3.65, II.3.73. Scalarization on each open set in a given flat frame, without replacing the original atlas. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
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


/-- Restrict a global flat trivialization, with no simple connectivity assumption. -/
def onOpen (U : Opens M) : c.LocalFlatGauge U where
  gauge := g.gauge
  locally_constant i := (g.locally_constant i).comp_continuous
    (show Continuous (fun x : ↥((U : Set M) ∩ c.U i) ↦
      (⟨x.val,trivial,x.property.2⟩ : ↥(((⊤ : Opens M) : Set M) ∩ c.U i))) from
      continuous_subtypeVal.subtype_mk _)
  transition i j x _ := g.transition i j x trivial

def localForms (U : Opens M) (q : ℕ) :
    Open.Space A U q ≃ₗ[ℂ] Open.Space A₀ U q :=
  ((onOpen c g U).scalarComponentsEquiv hc A A₀ q).trans
    (LinearEquiv.funUnique (Fin 1) ℂ (Open.Space A₀ U q))

omit [T2Space M] in
theorem localForms_d (U : Opens M) (q : ℕ) (a : Open.Space A U q) :
    localForms c hc A g U (q+1) (NativeOpenFlat.d c hc A U q a) =
      NativeOpenFlat.d c₀ hc₀ A₀ U q (localForms c hc A g U q a) :=
  (onOpen c g U).toScalarComponents_d hc A A₀ q a 0

omit [T2Space M] in
theorem localForms_apply (U : Opens M) (q : ℕ) (a : Open.Space A U q)
    (x : M) (v : Fin q → TangentSpace 𝓘(ℝ,E) x) :
    (localForms c hc A g U q a).val x v = g.nativeEquiv hc x (a.val x v) := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact (onOpen c g U).toScalarComponents_apply hc A A₀ a 0 x v

omit [T2Space M] in
theorem localForms_restrict (q : ℕ) (V W : Opens M) (h : V ≤ W) (a : Open.Space A W q) :
    localForms c hc A g V q (Open.restriction A V W h a) =
      Open.restriction A₀ V W h (localForms c hc A g W q a) := by
  apply Open.ext A₀
  intro x hx
  apply ContinuousAlternatingMap.ext
  intro v
  rw [localForms_apply, Open.restriction_apply _ _ _ _ _ hx,
    Open.restriction_apply _ _ _ _ _ hx,localForms_apply]

def toLine : (forms c hc A).Morphism (forms c₀ hc₀ A₀) where
  f q := { component := fun U ↦ (localForms c hc A g U q).toLinearMap
           natural := localForms_restrict c hc A g q }
  comm q U a := (localForms_d c hc A g U q a).symm

end ANNS.ChapterII.LocalDeRham.Gauge
