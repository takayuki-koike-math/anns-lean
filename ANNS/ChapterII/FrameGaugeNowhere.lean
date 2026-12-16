module

public import ANNS.ChapterII.FrameGaugeCoordinates

/-! # ANNS II.3.65, II.3.73. A frame as a global horizontal section with no zeroes. -/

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
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B]
    [DistribMulAction B (Fin 1 → ℂ)] [SMulCommClass B ℂ (Fin 1 → ℂ)]
    [ContinuousSMul B (Fin 1 → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))

open NativeIdentityCanonical NativeIdentityFlat Bundle
local notation "c₀" => cocycle M 1
local notation "hc₀" => flat M 1
local notation "A₀" => NativeIdentityCanonical.atlas M 1 E
local notation "ht₀" => transitions M 1


variable (s : (forms c hc A).Closed ⊤)

omit [T2Space M] [SigmaCompactSpace M] in
theorem restrict_at (U : Opens M) {x : M} (hx : x ∈ U)
    (v : Fin 0 → TangentSpace 𝓘(ℝ,E) x) :
    (Open.restriction A U ⊤ le_top s.val).val x v = valAt c hc A s x := by
  rw [Open.restriction_apply _ _ _ _ _ hx]
  exact congrArg _ (Subsingleton.elim _ _)

def ofSection (hs : ∀ x, valAt c hc A s x ≠ 0) : (forms c hc A).Frame where
  sec U := ⟨Open.restriction A U ⊤ le_top s.val,by
    have e := ((forms c hc A).d 0).natural U ⊤ le_top s.val
    rw [s.property,map_zero] at e
    exact e⟩
  res {V U} i := by
    change Open.restriction A V U i (Open.restriction A U ⊤ le_top s.val) = Open.restriction A V ⊤ le_top s.val
    apply Open.ext A
    intro x hx
    rw [Open.restriction_apply _ _ _ _ _ hx,Open.restriction_apply _ _ _ _ _ (i hx),
      Open.restriction_apply _ _ _ _ _ hx]
  nonzero U h := by
    obtain ⟨x,hx⟩ := h
    intro he
    let v : Fin 0 → TangentSpace 𝓘(ℝ,E) x := fun i ↦ i.elim0
    exact hs x ((restrict_at c hc A s U hx v).symm.trans
      (congrArg (fun a : Open.Space A U 0 ↦ a.val x v) he))

theorem nowhere (f : (forms c hc A).Frame) (x : M) :
    valAt c hc A (f.sec ⊤) x ≠ 0 := by
  intro h
  obtain ⟨i,hi⟩ := c.cover x
  obtain ⟨V,hx,hV,hco⟩ := shrink E (chartDomain c i) x hi
  obtain ⟨z,hz⟩ := coordinates_constant c hc A (f.sec ⊤) i V hV
  have he := (coordinates_zero c hc A (f.sec ⊤) i x).mpr h
  apply f.nonzero V ⟨x,hx⟩
  rw [← f.res (le_top : V ≤ ⊤)]
  apply Open.ext A
  intro y hy
  apply ContinuousAlternatingMap.ext
  intro v
  exact (restrict_at c hc A (f.sec ⊤) V hy v).trans
    ((coordinates_zero c hc A (f.sec ⊤) i y).mp ((hz y hy).trans ((hz x hx).symm.trans he)))

end ANNS.ChapterII.LocalDeRham.Gauge
