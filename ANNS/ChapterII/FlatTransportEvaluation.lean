module

public import ANNS.ChapterII.FlatTransportRecovery
public import ANNS.ChapterII.FlatTransportGlobal

/-! # ANNS II.3.65, II.3.73, II.3.83. The given local matrices act on forms in parallel coordinates. -/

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
    [ContinuousSMul B (Fin r → ℂ)] {R : Type} (T : Charts c d id R) (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (d.NativeFiber (F := Fin r → ℂ) hd))

theorem in_chart (a : R) (q : ℕ) (α : BundleConnection.Primal.Forms A q)
    (x : M) (hx : x ∈ T.V a) (v : Fin q → TangentSpace 𝓘(ℝ,E) x) :
    d.transition (T.target a) (d.cover x).choose x •
      (show Fin r → ℂ from
        (globalForms (T.along hc hd continuous_id) hc hd A D q α).val x v) =
    T.matrix a x •
      (c.transition (T.source a) (c.cover x).choose x • (show Fin r → ℂ from α.val x v)) := by
  rw [globalForms_apply]
  exact Charts.local_action continuous_id T hc hd a hx (show Fin r → ℂ from α.val x v)

theorem determined (P : Along c d id)
    (h : ∀ a, ∀ x ∈ T.V a,
      change c d id P.val (T.source a) (T.target a) x = T.matrix a x) (q : ℕ) :
    globalForms P hc hd A D q = globalForms (T.along hc hd continuous_id) hc hd A D q := by
  rw [T.unique hc hd continuous_id P h]

end ANNS.ChapterII.LocalDeRham.Change
