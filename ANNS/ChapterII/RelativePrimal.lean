module

public import ANNS.ChapterII.RelativeForms
public import ANNS.ChapterI.FlatCompactCylinderEquiv

/-! # ANNS II.3.73–74. Recover the region-supported de Rham complex of I.8.46. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

open CompactMV
namespace Relative

variable {U V : Opens M}

theorem region_support (U : Opens M) (p : ℕ) (s : BundleConnection.Primal.Forms A p) :
    s ∈ FlatCylinder.supported c hc A U p ↔
      (Open.globalEquiv A p).symm s ∈ (forms c hc A).Term (withinOpen U) p := by
  rw [forms_support]
  change _ ↔ IsCompact (closure {x | s.val x ≠ 0}) ∧ closure {x | s.val x ≠ 0} ⊆ U
  constructor
  · rintro ⟨K,hK,hU,hs⟩
    have he : closure {x | s.val x ≠ 0} ⊆ K :=
      closure_minimal (fun x hx ↦ Classical.byContradiction fun h ↦ hx (hs x h)) hK.isClosed
    exact ⟨hK.of_isClosed_subset isClosed_closure he,he.trans hU⟩
  · rintro ⟨hK,hU⟩
    exact ⟨_,hK,hU,fun x hx ↦ not_not.mp fun h ↦ hx (subset_closure h)⟩

def primalTerm (U : Opens M) (p : ℕ) :
    (forms c hc A).Term (withinOpen U) p ≃ₗ[ℂ] FlatCylinder.supported c hc A U p where
  toFun s := ⟨Open.globalEquiv A p s.val,(region_support c hc A U p _).mpr s.property⟩
  invFun s := ⟨(Open.globalEquiv A p).symm s.val,(region_support c hc A U p _).mp s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem primalTerm_d (U : Opens M) (p : ℕ) (x : (forms c hc A).Term (withinOpen U) p) :
    primalTerm c hc A U (p+1) ((forms c hc A).δs (withinOpen U) p x) =
      FlatCylinder.compactD c hc A U p (primalTerm c hc A U p x) :=
  Subtype.ext (Open.globalEquiv_d A (c.nativePrimalConnection hc A) x.val)

def primal (U : Opens M) (q : ℕ) :
    HdR c hc A U q ≃ₗ[ℂ] FlatCylinder.CompactH c hc A U q :=
  @NonnegativeCohomology.cohomologyEquiv
    (fun i ↦ ↥((forms c hc A).Term (withinOpen U) i))
    (fun i ↦ ↥(FlatCylinder.supported c hc A U i))
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
    ((forms c hc A).δs (withinOpen U)) ((forms c hc A).sqs (withinOpen U))
    (FlatCylinder.compactD c hc A U) (FlatCylinder.compactD_square c hc A U)
    (primalTerm c hc A U) (primalTerm_d c hc A U) q

def sheafPrimal (U : Opens M) (q : ℕ) :
    (Hs (withinOpen U) q).obj (flatSheaf c hc A) ≃ₗ[ℂ] FlatCylinder.CompactH c hc A U q :=
  (sheafForms c hc A U q).trans (primal c hc A U q)

end Relative

end ANNS.ChapterII.LocalDeRham
