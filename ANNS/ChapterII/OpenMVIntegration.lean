module

public import ANNS.ChapterII.OpenMVSignedSequence
public import ANNS.ChapterII.LocalDROpenIndependent

/-! # ANNS II.3.65–67. Integration commutes with all restrictions and with the boundary, in every degree. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.OpenFlat

open FunctionRegularity SheafModules NativeFixedIntegration
open scoped ContDiff Manifold
variable {J B : Type} {M : TopCat.{0}} {n : ℕ} [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ} [DistribMulAction B (Fin r → ℂ)]
    [SMulCommClass B ℂ (Fin r → ℂ)] [ContinuousSMul B (Fin r → ℂ)]
    (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

open Diagram
set_option maxRecDepth 4096
variable {U V W : Opens M}

theorem integration_restrict (i : V ≤ U) (q : ℕ) (x : NativeOpenFlat.Cohomology c hc A U q) :
    integrationNonnegativeCohomology c hc A O K V q
      (NativeOpenFlat.cohomologyRestriction c hc A V U i q x) =
    (currents c hc A).openRestrict i q (integrationNonnegativeCohomology c hc A O K U q x) := by
  obtain ⟨y,rfl⟩ := (localForms c hc A U q).surjective x
  rw [← forms_restrict,← localCurrent_induced,← localCurrent_induced,localCurrent_restrict]

theorem integration_boundary (h : U ⊔ V = ⊤) (q : ℕ)
    (x : NativeOpenFlat.Cohomology c hc A (U ⊓ V) q) :
    integrationNonnegativeCohomology c hc A O K ⊤ (q+1)
      ((forms c hc A).openBoundary (forms_resolution c hc A) h q x) =
    (currents c hc A).openBoundary (currents_resolution c hc A O K) h q
      (integrationNonnegativeCohomology c hc A O K (U ⊓ V) q x) := by
  obtain ⟨y,rfl⟩ := (localForms c hc A (U ⊓ V) q).surjective x
  rw [← localCurrent_induced]
  have he := (forms c hc A).openBoundary_apply (forms_resolution c hc A) h q y
  have ht := (currents c hc A).openBoundary_apply (currents_resolution c hc A O K) h q y
  exact (congrArg (integrationNonnegativeCohomology c hc A O K ⊤ (q+1)) he).trans
    ((ordinaryCurrent_induced c hc A O K (q+1) _).symm.trans ht.symm)

theorem localCurrent_independent (L : CompactExhaustion M) (U : Opens M) (q : ℕ) :
    localCurrent c hc A O K U q = localCurrent c hc A O L U q := by
  apply LinearEquiv.ext
  intro x
  change (currents c hc A).localCompare (currents_resolution c hc A O K) U q x =
    (currents c hc A).localCompare (currents_resolution c hc A O L) U q x
  have e := integration_independent c hc A O K L
  congr 2

theorem signed_independent (L : CompactExhaustion M) (U : Opens M) (p q : ℕ) (hp : p+q=n) :
    signed c hc A O K U p q hp = signed c hc A O L U p q hp := by
  rw [signed,signed,localCurrent_independent c hc A O K L]

end ANNS.ChapterII.LocalDeRham.OpenFlat
