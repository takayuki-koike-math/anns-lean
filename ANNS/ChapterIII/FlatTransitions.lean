module

public import ANNS.ChapterIII.AtlasSheaf

/-! # ANNS V.4.7–8. Unitary scalar transition functions on open overlaps -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FlatPrimitive

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry
open Filter Set
open scoped Topology ContDiff Manifold ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X}
variable {n : ℕ} {J : Type} {U : J → Opens X} {W T : Opens X}
variable {ρ τ : J → J → X → ℂ}

structure Flat (U : J → Opens X) (ρ : J → J → X → ℂ) : Prop where
  unit : ∀ i j x, x ∈ U i → x ∈ U j → ‖ρ i j x‖ = 1
  constant : ∀ i j x, x ∈ U i → x ∈ U j → ∀ᶠ y in 𝓝 x, ρ i j y = ρ i j x
  chain : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → ρ i j x * ρ j k x = ρ i k x

namespace Flat

theorem ne (h : Flat U ρ) (i j : J) {x : X} (hi : x ∈ U i) (hj : x ∈ U j) :
    ρ i j x ≠ 0 := by
  intro hz
  have he := h.unit i j x hi hj
  rw [hz,norm_zero] at he
  exact zero_ne_one he

theorem self (h : Flat U ρ) (i : J) {x : X} (hi : x ∈ U i) : ρ i i x = 1 :=
  mul_left_cancel₀ (h.ne i i hi hi) ((h.chain i i i x hi hi hi).trans (mul_one _).symm)

theorem cancel (h : Flat U ρ) (i j : J) {x : X} (hi : x ∈ U i) (hj : x ∈ U j) :
    ρ i j x * ρ j i x = 1 :=
  (h.chain i j i x hi hj hi).trans (h.self i hi)

theorem good (h : Flat U ρ) (A : Atlas X) (i j : J) {x : X}
    (hi : x ∈ U i) (hj : x ∈ U j) : A.Good (ρ i j) x :=
  (show A.Good (fun _ => ρ i j x) x from analyticAt_const).congr
    ((h.constant i j x hi hj).mono fun _ e => e.symm)

theorem inverse (h : Flat U ρ) : Flat U (fun i j x => (ρ i j x)⁻¹) where
  unit i j x hi hj := by rw [norm_inv,h.unit i j x hi hj,inv_one]
  constant i j x hi hj := (h.constant i j x hi hj).mono fun _ e => congrArg Inv.inv e
  chain i j k x hi hj hk := by rw [← h.chain i j k x hi hj hk,mul_inv]

theorem tensor (h : Flat U ρ) (g : Flat U τ) : Flat U (fun i j x => ρ i j x * τ i j x) where
  unit i j x hi hj := by rw [norm_mul,h.unit i j x hi hj,g.unit i j x hi hj,one_mul]
  constant i j x hi hj := by
    filter_upwards [h.constant i j x hi hj,g.constant i j x hi hj] with _ e f
    rw [e,f]
  chain i j k x hi hj hk := by
    rw [mul_mul_mul_comm,h.chain i j k x hi hj hk,g.chain i j k x hi hj hk]

theorem dual (h : Flat U ρ) : Flat U (fun i j x => conj (ρ i j x)) where
  unit i j x hi hj := by rw [Complex.norm_conj,h.unit i j x hi hj]
  constant i j x hi hj := (h.constant i j x hi hj).mono fun _ e => congrArg _ e
  chain i j k x hi hj hk := by rw [← map_mul,h.chain i j k x hi hj hk]

end Flat

end ANNS.ChapterIII.FlatPrimitive
