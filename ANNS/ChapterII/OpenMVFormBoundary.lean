module

public import ANNS.ChapterII.OpenMVFormPair

/-! # ANNS II.3.65–67. The actual de Rham boundary of I.8.53, with no extra sign. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.OpenFlat

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

open Diagram
open NativeOpenFlat
set_option maxRecDepth 4096
variable {U V W : Opens M}

theorem forms_boundary_class (h : U ⊔ V = ⊤) (q : ℕ)
    (x : (forms c hc A).OpenCycles (U ⊓ V) q) :
    cohomologyRestriction c hc A (U ⊔ V) ⊤ le_top (q+1)
      ((forms c hc A).openBoundary (forms_resolution c hc A) h q
        ((forms c hc A).openClass (U ⊓ V) q x)) =
    connectingOnQuotients c hc A U V q ((forms c hc A).openClass (U ⊓ V) q x) := by
  let D := forms c hc A
  obtain ⟨u,v,he⟩ := D.open_split h q x
  obtain ⟨z,hu,hv,hz⟩ := D.openBoundary_lift (forms_resolution c hc A) h q x u v he
  rw [hz]
  let t := D.resCycle (le_top : U ⊔ V ≤ ⊤) (q+1) z
  have h₁ : Open.diagonal A U V (q+1) t.val = pairD c hc A U V q (u,v) :=
    Prod.ext ((Open.restriction_comp A U (U ⊔ V) ⊤ le_sup_left le_top z.val).trans hu)
      ((Open.restriction_comp A V (U ⊔ V) ⊤ le_sup_right le_top z.val).trans hv)
  exact (D.openRestrict_class (le_top : U ⊔ V ≤ ⊤) (q+1) z).trans
    (connecting_cycle c hc A U V q x (u,v) t he h₁).symm

theorem forms_boundary (h : U ⊔ V = ⊤) (q : ℕ)
    (x : NativeOpenFlat.Cohomology c hc A (U ⊓ V) q) :
    cohomologyRestriction c hc A (U ⊔ V) ⊤ le_top (q+1)
      ((forms c hc A).openBoundary (forms_resolution c hc A) h q x) =
    connectingOnQuotients c hc A U V q x := by
  obtain ⟨s,rfl⟩ := (forms c hc A).openClass_surjective (U ⊓ V) q x
  exact forms_boundary_class c hc A h q s

theorem forms_connecting (h : U ⊔ V = ⊤) (q : ℕ) (x : SheafH c hc A (U ⊓ V) q) :
    whole c hc A (U ⊔ V) h (q+1) (localConnecting h q x) =
      connectingOnQuotients c hc A U V q (localForms c hc A (U ⊓ V) q x) := by
  rw [whole_apply,← forms_boundary c hc A h]
  apply congrArg (cohomologyRestriction c hc A (U ⊔ V) ⊤ le_top (q+1))
  exact ((forms c hc A).openBoundary_apply (forms_resolution c hc A) h q x).symm

end ANNS.ChapterII.LocalDeRham.OpenFlat
