module

public import ANNS.ChapterII.FlatTransportCoefficients
public import ANNS.ChapterII.LocalDRDeRham

/-! # ANNS II.3.65, II.3.73, II.3.83. Transport global forms pointwise, preserving their closed supports exactly. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Change

open FunctionRegularity SheafModules BundleConnection.Primal FlatMaps
open Filter Topology
open scoped ContDiff Manifold
variable {J L B : Type} {M : TopCat.{0}} [Group B] [TopologicalSpace B]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L M B}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (P : Along c d id) (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (d.NativeFiber (F := Fin r → ℂ) hd))

def globalForms (q : ℕ) :
    BundleConnection.Primal.Forms A q ≃ₗ[ℂ] BundleConnection.Primal.Forms D q :=
  (Open.globalEquiv A q).symm.trans ((openEquiv P hc hd A D ⊤ q).trans (Open.globalEquiv D q))

theorem globalForms_apply (q : ℕ) (a : BundleConnection.Primal.Forms A q)
    (x : M) (v : Fin q → TangentSpace 𝓘(ℝ,E) x) :
    (globalForms P hc hd A D q a).val x v =
      P.val x • (show Fin r → ℂ from a.val x v) :=
  linear_eval P hc hd A D ((Open.globalEquiv A q).symm a) x v

theorem globalForms_d (q : ℕ) (a : BundleConnection.Primal.Forms A q) :
    globalForms P hc hd A D (q+1) (FlatPrimalDeRham.d c hc A q a) =
      FlatPrimalDeRham.d d hd D q (globalForms P hc hd A D q a) := by
  obtain ⟨b,rfl⟩ := (Open.globalEquiv A q).surjective a
  have e : Open.globalEquiv A (q+1) (NativeOpenFlat.d c hc A ⊤ q b) =
      FlatPrimalDeRham.d c hc A q (Open.globalEquiv A q b) :=
    Open.globalEquiv_d A (c.nativePrimalConnection hc A) b
  rw [← e]
  simp only [globalForms,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  exact (congrArg (Open.globalEquiv D (q+1)) (linear_d P hc hd A D b)).trans
    (Open.globalEquiv_d D (d.nativePrimalConnection hd D) (linear P hc hd A D ⊤ q b))

theorem zero_iff (q : ℕ) (a : BundleConnection.Primal.Forms A q) (x : M) :
    (globalForms P hc hd A D q a).val x = 0 ↔ a.val x = 0 := by
  constructor
  · intro h
    apply ContinuousAlternatingMap.ext
    intro v
    apply (MulAction.injective (P.val x) : Function.Injective
      (fun z : Fin r → ℂ ↦ P.val x • z))
    refine (globalForms_apply P hc hd A D q a x v).symm.trans ?_
    rw [h]
    exact (smul_zero (P.val x) : P.val x • (0 : Fin r → ℂ) = 0).symm
  · intro h
    apply ContinuousAlternatingMap.ext
    intro v
    rw [globalForms_apply,h]
    exact (smul_zero (P.val x) : P.val x • (0 : Fin r → ℂ) = 0)

theorem support (q : ℕ) (a : BundleConnection.Primal.Forms A q) :
    closure {x : M | (globalForms P hc hd A D q a).val x ≠ 0} = closure {x : M | a.val x ≠ 0} := by
  simp only [Ne,zero_iff]

end ANNS.ChapterII.LocalDeRham.Change
