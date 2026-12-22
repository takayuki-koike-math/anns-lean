module

public import ANNS.ChapterIII.JetNormalization

/-! # ANNS V.4.8. Restrictions of the two summands are opposite local constants -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.NormalJet

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry ComplexTangent
open Atlas Filter Set
open scoped Topology ContDiff Manifold ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {n m k l : ℕ} {J : Type}
    {x : X} {z : S} {i j : J}
variable (B : IsSubmanifold A S) (P : Patches A S J n)
variable {ρ t a : J → J → X → ℂ}
namespace Patches
variable {P} {b : J → J → X → ℂ} {v : J → S → ℂ}

include B in
theorem Hol.fixed_of_pair (ha : P.Hol a) (hb : P.Hol b)
    (h : ∀ i j (z : S), z ∈ P.U i → z ∈ P.U j → a i j z.val + conj (b i j z.val) = 0) :
    P.Fixed a ∧ P.Fixed b := by
  have e (i j : J) (z : S) (hi : z ∈ P.U i) (hj : z ∈ P.U j) :
      ∀ᶠ y in 𝓝 z, conj (a i j y.val) = -b i j y.val ∧
        conj (b i j y.val) = -a i j y.val := by
    filter_upwards [(P.U i).isOpen.eventually_mem hi,(P.U j).isOpen.eventually_mem hj]
      with y hy hz
    have he := eq_neg_of_add_eq_zero_left (h i j y hy hz)
    simp only [he,map_neg,starRingEnd_self_apply,neg_neg,and_self]
  constructor
  · intro i j z hi hj
    apply (ha.center_good B i j z hi hj).constant_near
    exact (hb.center_good B i j z hi hj).negative.congr
      ((e i j z hi hj).mono fun _ he => he.1.symm)
  · intro i j z hi hj
    apply (hb.center_good B i j z hi hj).constant_near
    exact (ha.center_good B i j z hi hj).negative.congr
      ((e i j z hi hj).mono fun _ he => he.2.symm)

theorem center_pair (ha : FlatPrimitive.Primitive B.atlas P.U (center ρ) (center a) v)
    {p q : J → S → ℂ} (hp : ∀ i (z : S), z ∈ P.U i → v i z = p i z + conj (q i z))
    (i j : J) (z : S) (hi : z ∈ P.U i) (hj : z ∈ P.U j) :
    P.correction ρ a p i j z.val +
      conj (P.correction (starEdge ρ) 0 q i j z.val) = 0 := by
  have e := ha.2 i j z hi hj
  simp only [center,hp i z hi,hp j z hj] at e
  simp only [correction,starEdge,P.here hi,P.here hj,Pi.zero_apply,map_sub,map_mul,
    map_zero,starRingEnd_self_apply]
  linear_combination -e

theorem shifted_pair (ha : FlatPrimitive.Primitive B.atlas P.U (center ρ) (center a) v)
    {p q : J → S → ℂ} (hp : ∀ i (z : S), z ∈ P.U i → v i z = p i z + conj (q i z))
    (hi : z ∈ P.U i) (hj : z ∈ P.U j) :
    ∀ᶠ x in 𝓝 z.val,
      P.shifted (P.correction ρ a p) i j x +
        conj (P.shifted (P.correction (starEdge ρ) 0 q) i j x) =
      P.correction ρ a v i j x := by
  have hm (l d : J) (hl : z ∈ P.U l) (hd : z ∈ P.U d) :
      ∀ᶠ x in 𝓝 z.val, P.proj l x ∈ P.U d :=
    (P.cont hl).eventually ((P.U d).isOpen.eventually_mem (by rwa [P.here hl]))
  filter_upwards [hm i i hi hi,hm i j hi hj,hm j j hj hj] with x e f g
  have eq := center_pair B ha hp i j _ e f
  have ed : P.correction ρ a p i j x + conj (P.correction (starEdge ρ) 0 q i j x) =
      P.correction ρ a v i j x := by
    simp only [correction,starEdge,hp i _ e,hp j _ g,Pi.zero_apply,map_sub,map_mul,map_zero,
      starRingEnd_self_apply]
    ring
  unfold shifted
  rw [map_sub,← ed]
  linear_combination -eq

end Patches

end ANNS.ChapterIII.NormalJet
