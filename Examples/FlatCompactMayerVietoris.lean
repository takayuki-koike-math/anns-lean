import ANNS.ChapterII.RelativeIntegration
import ANNS.ChapterII.RelativeFormSequence
import ANNS.ChapterII.RelativeCurrentSequence

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open LocalDeRham NativeFixedIntegration
open scoped ContDiff Manifold
variable {J B : Type} {M : TopCat.{0}} {n : ℕ} [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ} [DistribMulAction B (Fin r → ℂ)]
    [SMulCommClass B ℂ (Fin r → ℂ)] [ContinuousSMul B (Fin r → ℂ)]
    (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)
    {U V : Opens M} (h : U ⊔ V = ⊤)
open LocalDeRham.Relative
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 900000

-- Classes on an open set are computed with supports compactly contained in it.
example (q : ℕ) : Function.Bijective (Relative.integrate c hc A O K U q) :=
  (Relative.integrate c hc A O K U q).bijective

-- Exactness at the union for forms. The second extension occurs with a minus sign.
example (q : ℕ) (z : CompactDeRham c hc A q) :
    formsBoundary c hc A h q z = 0 ↔
      ∃ (x : HdR c hc A U q) (y : HdR c hc A V q),
        extendForms c hc A U q x - extendForms c hc A V q y = z :=
  ((proposition_3_74_forms c hc A h).2 q).2.1 z

-- Computing the boundary before or after integration gives the same class.
example (q : ℕ) (z : CompactDeRham c hc A q) :
    currBoundary c hc A O K h q (formula73 c hc A O K q z) =
      Relative.integrate c hc A O K (U ⊓ V) (q+1) (formsBoundary c hc A h q z) :=
  integrate_boundary c hc A O K h q z

-- A pair of current classes comes from the intersection iff the extensions agree.
example (q : ℕ) (x : Hcurr c hc A U q) (y : Hcurr c hc A V q) :
    extendCurr c hc A U q x = extendCurr c hc A V q y ↔
      ∃ z : Hcurr c hc A (U ⊓ V) q,
        (currents c hc A).extend inf_le_left q z = x ∧
        (currents c hc A).extend inf_le_right q z = y :=
  ((proposition_3_74_currents c hc A O K h).2 q).1 x y
