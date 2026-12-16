module

public import ANNS.ChapterII.PeriodEdgeArbitrary

/-! # ANNS II.3.81–84. Integration agrees with the sheaf map on every cover, in every degree. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.CechPeriod

open scoped ContDiff Manifold Simplicial
open Integral.CechSimplicial Integral.FirstQuadrant
open OrderedCech.TopologicalComparison OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {M : TopCat.{0}} {ι : Type} (U : ι → Opens M)

open SmoothSingular
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]

open Bundle NativeIdentityFlat NativeIdentityCanonical
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

open LocalDeRham LocalDeRham.ScalarDescent
open OrderedCech.Parallel
attribute [local instance] ANNS.ChapterII.sections_additive
local notation "c₀" => cocycle M 1
local notation "hc₀" => flat M 1
local notation "A₀" => NativeIdentityCanonical.atlas M 1 E
local notation "ht₀" => transitions M 1

variable (hu : iSup U = ⊤)

theorem kappa_period (m : ℕ) (z : OrderedCech.Comparison.Hc (GX M ℂ) U m) :
    ordinaryPeriodCohomology D m (deRham E D m (viaKappa U hu m z)) =
      SingularEdge.toSingular hu ℂ m z := by
  obtain ⟨a,ha,rfl⟩ := cl_surj z
  let y := deRham E D m (viaKappa U hu m (cl a ha))
  obtain ⟨w,hw⟩ := Submodule.Quotient.mk_surjective _ ((Primitive.toGlobal E U D hu m).symm y)
  have hw' : formClass U E m w = (Primitive.toGlobal E U D hu m).symm y := hw
  obtain ⟨v,hv,hvg⟩ := global_image U E D hu m w
  rw [hw',LinearEquiv.apply_symm_apply] at hv
  obtain ⟨b,hb⟩ := exists_ordinary m (SingularEdge.toSingular hu ℂ m (cl a ha))
  obtain ⟨t,ht,he⟩ := sections_ordinary U E D hu m a ha b hb
  have h₁ := NativeCechFlat.globalGeneralTotal_classOf c₀ hc₀ A₀ U m w
  have h₂ := sections_total U E D hu m a ha
  have h₃ := (congrArg (NativeCechFlat.globalGeneralTotalEquiv c₀ hc₀ A₀ U m) hw').trans h₂
  have ht' := transport _ _ (periodHom U E D) hvg ht (h₁.symm.trans h₃)
  have h₄ := detect U E hu (toSC v) (pull (subcomplex E M).ι m b)
    (by rw [union_class,he]; exact ht')
  exact (ordinaryPeriod_unique D m y _ ((ordinary_value E m b).trans
    (h₄.symm.trans hv))).symm.trans hb

theorem example_3_82_cover (m : ℕ) (z : OrderedCech.Comparison.Hc (GX M ℂ) U m) :
    example_3_82_singular D m (SingularEdge.toSingular hu ℂ m z) = kappa (GX M ℂ) m hu z := by
  have he := (constantsSingular_period c₀ hc₀ A₀ ht₀ D m (viaKappa U hu m z)).trans
    (kappa_period U E D hu m z)
  rw [← he,example_3_82_singular,AddEquiv.trans_apply]
  exact (congrArg (constantCohomology M m)
    ((constantsSingular c₀ hc₀ A₀ ht₀ D m).symm_apply_apply (viaKappa U hu m z))).trans
      ((constantCohomology M m).apply_symm_apply _)

end ANNS.ChapterII.CechPeriod
