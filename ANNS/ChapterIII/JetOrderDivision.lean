module

public import ANNS.ChapterIII.JetCochains

/-! # ANNS V.4.8. The transition error after holomorphic division -/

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
variable {P}

theorem Through.divided (h : P.Through ρ a (k+1))
    (ha : P.Hol a) (hz : P.Vanish a) (hρ : P.Unitary ρ)
    (ht : P.Unitary t) (ho : P.Order t m) (hk : k+1 ≤ m) :
    P.Through (twist ρ t) (P.divided a) k := by
  intro i j l z hi hj hl
  have hg := (ha.divided hz).delta_good (hρ.divided ht) hi hj hl
  apply DvdAt.cancel hi hg
  have hw : DvdAt A (P.w i) (m+1)
      (fun x => t i j x * P.w j x - P.w i x) z.val := ho i j z hi hj
  have he := (hw.lower (P.good_w hi) (Nat.succ_le_succ hk)).mul
    (good_mul ((hρ.divided ht).good hi hj) ((ha.quotient hz hj hl).1))
  apply ((h i j l z hi hj hl).sub he).congr
  filter_upwards [(ha.quotient hz hi hj).2,(ha.quotient hz hi hl).2,
    (ha.quotient hz hj hl).2,ht.inverse_near hi hj] with x e f g hn
  simp only [delta,twist,e,f,g]
  field_simp
  ring

end Patches

end ANNS.ChapterIII.NormalJet
