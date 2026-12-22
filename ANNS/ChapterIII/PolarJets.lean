module

public import ANNS.ChapterIII.PoleCutoff

/-! # ANNS V.4.6. Global squared pole, smooth correction and exceptional set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry ComplexTangent
open Atlas Filter Set
open NormalJet NormalJet.Patches
open scoped Topology ContDiff Manifold ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {m k l : ℕ} {J : Type}
    {x : X} {z : S} {i j : J}
variable (B : IsSubmanifold A S) (P : Patches A S J 1)
variable {ρ t a : J → J → X → ℂ}
open AnalyticGeometry.Intersection.CurveChange Metric
variable {v : J → S → ℂ} {p q : S → ℂ}

/-- The estimates needed before the Levi calculation. The remainder has
smooth factors and m+1 normal factors. All identities are in germs along
the indicated windows, including over critical points. -/
structure PolarJets (m : ℕ) where
  s : X → ℝ
  χ : X → ℝ
  v : J → S → ℂ
  u : J → X → ℂ
  E : J → X → ℂ
  c : J → ℕ → ℕ → S → ℂ
  cover : DerivativeCover B P v
  pluri : ∀ i, Coeff.Valid B.atlas (P.U i) m (c i)
  center : ∀ i, Set.EqOn (c i 0 0) (v i) (P.U i)
  equation : ∀ i x, u i x = Coeff.eval m (c i) (P.proj i x) (P.w i x)
  smooth : ∀ i (z : S), z ∈ P.U i →
    ∀ᶠ x in 𝓝 z.val, Nice A (fun y => -u i y + E i y) x
  error : ∀ i (z : S), z ∈ P.U i → Remainder A (P.w i) z.val (m+1) (E i)
  formula : ∀ i (z : S), z ∈ P.U i → ∀ᶠ y in 𝓝 z.val, P.w i y ≠ 0 →
    s y = ‖principal m (P.w i y) + (-u i y + E i y)‖ ^ 2
  cut : A.RealCOn ∞ χ univ
  near_critical : ∀ z ∈ cover.exceptions, ∀ᶠ x in 𝓝 z.val,
    χ x = ‖DerivativeCover.zcoord ((P.frame (cover.index z)).e x)‖ ^ 2

variable {P B}

theorem polar_jets [T2Space X] [CompactSpace S] [PreconnectedSpace S]
    {b : B.atlas.Pure 1} (g : Fundamental.Metric b) (hg : g.Kahler)
    (hm : 0 < m) (ht : P.Unitary t) (ho : P.Order t m) (hn : Obstructed P t m) :
    Nonempty (PolarJets B P m) := by
  obtain ⟨v,u,c,hv,hc,_⟩ := pole_solution g hg hm ht ho hn
  obtain ⟨d⟩ := derivative_cover hm ht ho hn hv
  obtain ⟨χ,hχ,he⟩ := d.cutoff
  obtain ⟨D⟩ := has_windows P
  exact ⟨D.modulusSq t m u,χ,v,u,D.error (weight t m) (edge P t m) u,c,d,
    hc.coefficients,hc.prescribed,hc.polynomial,
    fun _ _ hi => D.near_correction (unitary ht m) (edge_good hm ho) hc.solution hi,
    fun _ _ hi => D.error_order hc.solution hi,
    fun _ _ hi => D.formula hm ht ho hi u,hχ,he⟩

end ANNS.ChapterIII.UedaLevi
