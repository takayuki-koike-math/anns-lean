module

public import ANNS.ChapterII.FrameGaugeFromFrame
public import ANNS.ChapterII.FrameGaugeCompare

/-! # ANNS II.3.65, II.3.73. Intrinsic frame, scalar de Rham comparison and compact support. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Gauge

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (c : CousinData.Cocycle J M (FlatLinearGroup.LinearGroup 1)) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))

variable (f : (forms c hc A).Frame)


open NativeIdentityCanonical Bundle
local notation "c₀" => cocycle M 1
local notation "hc₀" => flat M 1
local notation "A₀" => NativeIdentityCanonical.atlas M 1 E
local notation "ht₀" => transitions M 1

def fromSection (s : (forms c hc A).Closed ⊤) (hs : ∀ x, valAt c hc A s x ≠ 0) :
    c.LocalFlatGauge ⊤ :=
  fromFrame c hc A (ofSection c hc A s hs)

theorem fromSection_value (s : (forms c hc A).Closed ⊤)
    (hs : ∀ x, valAt c hc A s x ≠ 0) (x : M) :
    (fromSection c hc A s hs).nativeEquiv hc x (valAt c hc A s x) = 1 := by
  have h : valAt c hc A (ofSection c hc A s hs |>.sec ⊤) x = valAt c hc A s x :=
    restrict_at c hc A s ⊤ (x := x) trivial _
  rw [← h]
  exact fromFrame_value c hc A _ x

theorem fromFrame_unique (g : c.LocalFlatGauge ⊤) (i : J) (x : M) (hx : x ∈ c.U i) :
    (fromFrame c hc A (frame c hc A g)).gauge i x = g.gauge i x := by
  let v := valAt c hc A ((frame c hc A g).sec ⊤) x
  let k := (c.cover x).choose
  let a := fromFrame c hc A (frame c hc A g)
  have h₁ : a.gauge k x • v = (1 : Fin 1 → ℂ) := fromFrame_value c hc A (frame c hc A g) x
  have h₂ : g.gauge k x • v = (1 : Fin 1 → ℂ) :=
    section_value c hc A g ⊤ x trivial _
  have he : a.gauge k x = g.gauge k x := by
    apply inv_injective
    apply unit_ext
    rw [← h₁, inv_smul_smul, h₁, ← h₂, inv_smul_smul]
  exact (a.transition k i x trivial (c.cover x).choose_spec hx).symm.trans
    ((congrArg (fun z ↦ z * c.transition k i x) he).trans
      (g.transition k i x trivial (c.cover x).choose_spec hx))

variable (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

theorem fixed_ordinary (q : ℕ) (x : (H M q).obj (constants M)) :
    scalarH c hc A (fromFrame c hc A f) D q (frameOrdinary c hc A f q x) =
      scalarOrdinary c₀ hc₀ A₀ ht₀ D q x := by
  simpa only [frame_fromFrame] using ordinary c hc A (fromFrame c hc A f) D q x

theorem fixed_compact (L : CompactExhaustion M) (q : ℕ) (x : (Hc M q).obj (constants M)) :
    compactH c hc A (fromFrame c hc A f) D L q (frameCompact c hc A f q x) =
      scalarCompact c₀ hc₀ A₀ ht₀ D L q x := by
  simpa only [frame_fromFrame] using compact c hc A (fromFrame c hc A f) D L q x

end ANNS.ChapterII.LocalDeRham.Gauge
