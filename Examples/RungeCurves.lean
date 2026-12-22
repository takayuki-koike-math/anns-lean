import ANNS.ChapterIII.RungeCurves

noncomputable section
open Set Filter Function TopologicalSpace
open ANNS.ChapterIII ComplexGeometry AnalyticGeometry CurveRunge
open Ohsawa KodairaEmbedding Cartier Cartier.Twist Fractions
open HolBundle.Presentation HolBundle.Presentation.Hodge

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] [ConnectedSpace X] {A : Atlas X}
    (b : A.Pure 1) {D : Weil.Divisor A.object} (hD : Weil.Effective D) (hd : D ≠ 0)
    {h : (divisorLine A D).data.Metric} (hp : h.IsPositive) (c : ℝ)
local notation "Ω" => outside A D
local notation "U₀" => sublevel b hD hp c

include hd in
example (u : (A.openAtlas Ω).Ring U₀) :
    ∃ s : ℕ → Limit hD,∀ K : Set U₀,IsCompact K →
      TendstoUniformlyOn (fun n x => (restriction hD (s n)).val x.val) u.val atTop K :=
  (proposition_2_179 b hD hd).1 h hp c u

include b hd in
example :
    let _ := compactOpenTopology A Ω
    DenseRange (restriction hD) :=
  dense_limit b hD hd

include b in
example (f : M A.object ⊤) (hf : PolesIn A.manifold f (Weil.support D)) :
    ∃ s : Limit hD,meromorphic (effectiveCartier hD) s = f :=
  (poles_iff b hD f).mpr hf

include b hD hd in
example : ∃ h : (divisorLine A D).data.Metric,h.IsPositive :=
  positive_metric b hD hd
