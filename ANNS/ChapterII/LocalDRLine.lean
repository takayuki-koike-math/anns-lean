module

public import ANNS.ChapterII.LocalDRFrameIso
public import ANNS.ChapterII.LocalDRDeRham
public import ANNS.ChapterI.NativeIdentityFlatZero

/-! # ANNS II.3.65, II.3.73. A fixed global flat frame identifies the kernel sheaf with the complex constants. -/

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
    [Group B] [TopologicalSpace B]
    [DistribMulAction B (Fin 1 → ℂ)] [SMulCommClass B ℂ (Fin 1 → ℂ)]
    [ContinuousSMul B (Fin 1 → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))

abbrev constants (X : TopCat.{0}) := Regular (Coeff X)

theorem line_rank : (forms c hc A).RankOne := by
  intro U hU
  have e := NonnegativeCohomology.zeroEquiv _ (NativeOpenFlat.d_square c hc A U)
  exact e.finrank_eq.symm.trans (NativeOpenFlat.contractible_finrank_zero c hc A U)

def frameIso (s : (forms c hc A).Frame) : constants M ≅ flatSheaf c hc A :=
  s.iso (line_rank c hc A)

def frameOrdinary (s : (forms c hc A).Frame) (q : ℕ) :
    (H M q).obj (constants M) ≃ₗ[ℂ] FlatPrimalDeRham.Cohomology c hc A q :=
  ((H M q).mapIso (frameIso c hc A s)).toLinearEquiv.trans (example_3_65_forms c hc A q)

def frameCompact (s : (forms c hc A).Frame) (q : ℕ) :
    (Hc M q).obj (constants M) ≃ₗ[ℂ] CompactDeRham c hc A q :=
  ((Hc M q).mapIso (frameIso c hc A s)).toLinearEquiv.trans (example_3_73_forms c hc A q)

open NativeIdentityFlat

variable (ht : ∀ i j x, x ∈ c.U i → x ∈ c.U j → c.transition i j x = 1)

/-- The section 1 in the trivialization defined by the chosen frame. -/
def identityFrame : (forms c hc A).Frame where
  sec U := constantCycles c hc A ht U 1
  res i := restriction_constant c hc A ht _ _ i _
  nonzero U hU := by
    obtain ⟨x,hx⟩ := hU
    intro he
    have h := congrArg (fun z : Open.Space A U 0 ↦
      (show Fin 1 → ℂ from z.val x (fun i : Fin 0 ↦ i.elim0)) 0) he
    change (show Fin 1 → ℂ from
      (constantForm c hc A ht U 1).val x (fun i : Fin 0 ↦ i.elim0)) 0 = 0 at h
    exact one_ne_zero ((congrFun (constantForm_apply c hc A ht U 1 hx
      (fun i : Fin 0 ↦ i.elim0)) 0).symm.trans h)

def identityFrameIso : constants M ≅ flatSheaf c hc A :=
  frameIso c hc A (identityFrame c hc A ht)

end ANNS.ChapterII.LocalDeRham
