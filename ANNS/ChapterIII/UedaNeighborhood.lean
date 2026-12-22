module

public import ANNS.ChapterIII.UedaCoverSign
public import ANNS.ChapterIII.UedaLeviTrace

/-! # ANNS V.4.6. Passing from germs to an open neighborhood and a common global function -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2290000
set_option synthInstance.maxHeartbeats 220000

open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
open TopologicalSpace ANNS ANNS.ChapterII ComplexGeometry ComplexTangent
open Atlas Filter Set Wirtinger Levi NormalJet NormalJet.Patches
open AnalyticGeometry.Intersection.CurveChange
open scoped Topology Manifold ContDiff ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {J : Type} {m k : ℕ} {B : IsSubmanifold A S} {P : Patches A S J 1}
    {x : X} {z : S} {i : J} {t ε δ : ℝ}

/-- Any admitted patch with the required sign suffices at a point. -/
def Region (P : Patches A S J 1) (φ : X → ℝ) (Q : (ℂ × ℂ → ℝ) → Prop) : Prop :=
  ∃ U : Set X, IsOpen U ∧ S ⊆ U ∧ ∀ x ∈ U \ S,
    ∃ i : J, x ∈ (adapted P i).source ∧
      ContDiffAt ℝ ∞ (φ ∘ (adapted P i).symm) (adapted P i x) ∧
      Q (traceAt (adapted P i) φ x)

def positiveTest (q : ℂ × ℂ → ℝ) : Prop := ∀ v, v ≠ 0 → 0 < q v
def negativeTest (q : ℂ × ℂ → ℝ) : Prop := ∃ v, q v < 0

/-- A smooth, positive coefficient in every chosen normal equation of
the system, with value one at every point of the axis. -/
def Factors (P : Patches A S J 1) (a : ℝ) (φ : X → ℝ) : Prop :=
  ∀ (z : S) (i : J), z ∈ P.U i → ∃ b : X → ℝ, ∀ᶠ x in 𝓝 z.val,
    x ∈ (adapted P i).source ∧
    ContDiffAt ℝ ∞ (b ∘ (adapted P i).symm) (adapted P i x) ∧
    0 < b x ∧ (x ∈ S → b x = 1) ∧
    (x ∉ S → φ x = ‖P.w i x‖ ^ (-a) * b x)

theorem around_puncture (hi : z ∈ P.U i) {F : ℂ × ℂ → Prop}
    (h : ∀ᶠ y in Plane.puncture (adapted P i z.val), F y) :
    ∀ᶠ x in 𝓝 z.val, x ∈ (adapted P i).source ∧ (x ∉ S → F (adapted P i x)) := by
  let e := adapted P i
  have hh : ∀ᶠ y in 𝓝 (e z.val), y.2 ≠ 0 → F y := eventually_inf_principal.mp h
  filter_upwards [e.open_source.eventually_mem (admitted hi),
    (e.continuousAt (admitted hi)).eventually hh] with x hx he
  exact ⟨hx,fun hn => he (mt (adapted_locus hx).mpr hn)⟩

theorem region_of_germs {φ : X → ℝ} {Q : (ℂ × ℂ → ℝ) → Prop}
    (h : ∀ z : S, ∃ i : J, z ∈ P.U i ∧
      ∀ᶠ y in Plane.puncture (adapted P i z.val),
      ContDiffAt ℝ ∞ (φ ∘ (adapted P i).symm) y ∧
      Q (fun v => (levi (rc (φ ∘ (adapted P i).symm)) y v v).re)) :
    Region P φ Q := by
  let V : Set X := {x | x ∉ S → ∃ i : J, x ∈ (adapted P i).source ∧
    ContDiffAt ℝ ∞ (φ ∘ (adapted P i).symm) (adapted P i x) ∧ Q (traceAt (adapted P i) φ x)}
  refine ⟨interior V,isOpen_interior,?_,fun _ hx => interior_subset hx.1 hx.2⟩
  intro x hx
  obtain ⟨i,hi,hd⟩ := h ⟨x,hx⟩
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [around_puncture hi hd] with y hy hn
  obtain ⟨hs,hq⟩ := hy.2 hn
  refine ⟨i,hy.1,hs,?_⟩
  rw [show traceAt (adapted P i) φ y = _ from funext (trace_value (adapted P i) φ y hs)]
  exact hq

end ANNS.ChapterIII.UedaLevi
