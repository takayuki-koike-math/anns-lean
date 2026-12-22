module

public import ANNS.ChapterIII.JetNormalizedPair
public import ANNS.ChapterIII.JetOrderDivision

/-! # ANNS V.4.8. Two normalized holomorphic cochains with the same order bound -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2520000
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
variable {P} {v : J → S → ℂ}

theorem split_residual (hρ : P.Unitary ρ) (ha : P.Hol a) (hd : P.Through ρ a k)
    (hv : FlatPrimitive.Primitive B.atlas P.U (center ρ) (center a) v) :
    ∃ b c : J → J → X → ℂ, P.Hol b ∧ P.Vanish b ∧ P.Through ρ b k ∧
      P.Hol c ∧ P.Vanish c ∧ P.Through (starEdge ρ) c k ∧
      ∀ i j (z : S), z ∈ P.U i → z ∈ P.U j →
        ∀ᶠ x in 𝓝 z.val, b i j x + conj (c i j x) = P.correction ρ a v i j x := by
  choose p q hp hq he using fun i => P.split B i (hv.1 i)
  let g := fun i z => conj (q i z)
  have hg (i : J) (z : S) (hi : z ∈ P.U i) : B.atlas.Good (g i) z := hq i z hi
  have eq (i : J) (z : S) (hi : z ∈ P.U i) : v i z = p i z + conj (g i z) := by
    rw [he i hi,Pi.add_apply,show g i z = conj (q i z) from rfl,starRingEnd_self_apply]
  let b := P.correction ρ a p
  let c := P.correction (starEdge ρ) 0 g
  have hb : P.Hol b := ha.correction B hρ hp
  have hc : P.Hol c := P.hol_zero.correction B hρ.dual hg
  obtain ⟨fb,fc⟩ := hb.fixed_of_pair B hc (center_pair B hv eq)
  exact ⟨P.shifted b,P.shifted c,hb.shifted fb,P.shifted_vanish b,
    (hd.correction hρ p).shifted hρ fb,hc.shifted fc,P.shifted_vanish c,
    ((P.through_zero (starEdge ρ) k).correction hρ.dual g).shifted hρ.dual fc,
    fun _ _ _ hi hj => shifted_pair B hv eq hi hj⟩

theorem split_divided (hρ : P.Unitary ρ) (ht : P.Unitary t) (ho : P.Order t m) (hk : k+1 ≤ m)
    (ha : P.Hol a) (hd : P.Through ρ a (k+1))
    (hv : FlatPrimitive.Primitive B.atlas P.U (center ρ) (center a) v) :
    ∃ d e : J → J → X → ℂ, P.Hol d ∧ P.Through (twist ρ t) d k ∧
      P.Hol e ∧ P.Through (twist (starEdge ρ) t) e k ∧
      ∀ i j (z : S), z ∈ P.U i → z ∈ P.U j →
        ∀ᶠ x in 𝓝 z.val, P.w i x * d i j x + conj (P.w i x * e i j x) =
          P.correction ρ a v i j x := by
  obtain ⟨b,c,hb,zb,db,hc,zc,dc,e⟩ := split_residual B hρ ha hd hv
  refine ⟨P.divided b,P.divided c,hb.divided zb,db.divided hb zb hρ ht ho hk,
    hc.divided zc,dc.divided hc zc hρ.dual ht ho hk,?_⟩
  intro i j z hi hj
  filter_upwards [(hb.quotient zb hi hj).2,(hc.quotient zc hi hj).2,e i j z hi hj]
    with y u w r
  rw [← u,← w,r]

end Patches

end ANNS.ChapterIII.NormalJet
