module

public import ANNS.ChapterIII.JetCochains

/-! # ANNS V.4.8. Normalizing holomorphic summands by their locally constant restrictions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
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

def correction (ρ a : J → J → X → ℂ) (u : J → S → ℂ)
    (i j : J) (x : X) : ℂ :=
  a i j x - (ρ i j x * u j (P.proj j x) - u i (P.proj i x))

def shifted (a : J → J → X → ℂ) (i j : J) (x : X) : ℂ :=
  a i j x - a i j (P.proj i x).val

def Fixed (a : J → J → X → ℂ) : Prop :=
  ∀ i j (z : S), z ∈ P.U i → z ∈ P.U j →
    ∀ᶠ y in 𝓝 z, a i j y.val = a i j z.val

theorem shifted_vanish (a : J → J → X → ℂ) : P.Vanish (P.shifted a) := by
  intro i j z hi _
  rw [shifted,P.here hi,sub_self]

theorem through_zero (ρ : J → J → X → ℂ) (k : ℕ) : P.Through ρ 0 k := by
  intro i j l z _ _ _
  exact DvdAt.of_zero A _ _ (Eventually.of_forall fun y => by simp [delta])

theorem hol_zero : P.Hol 0 := fun _ _ _ _ _ => analyticAt_const

variable {P}

theorem Hol.correction (ha : P.Hol a) (hρ : P.Unitary ρ) {u : J → S → ℂ}
    (hu : ∀ i y, y ∈ P.U i → B.atlas.Good (u i) y) :
    P.Hol (P.correction ρ a u) :=
  fun i j z hi hj => good_sub (ha i j z hi hj)
    (good_sub (good_mul (hρ.good hi hj) (P.lift_good B hj (hu j z hj)))
      (P.lift_good B hi (hu i z hi)))

theorem Through.correction (ha : P.Through ρ a k) (hρ : P.Unitary ρ) (u : J → S → ℂ) :
    P.Through ρ (P.correction ρ a u) k := by
  intro i j l z hi hj hl
  apply (ha i j l z hi hj hl).congr
  filter_upwards [hρ.chain hi hj hl] with y he
  simp only [delta,Patches.correction,← he]
  ring

theorem Fixed.near (h : P.Fixed a) (hi : z ∈ P.U i) (hj : z ∈ P.U j) :
    ∀ᶠ x in 𝓝 z.val, a i j (P.proj i x).val = a i j z.val := by
  have he : Tendsto (P.proj i) (𝓝 z.val) (𝓝 z) := by
    simpa only [P.here hi] using (P.cont hi).tendsto
  exact he.eventually (h i j z hi hj)

theorem Hol.shifted (ha : P.Hol a) (h : P.Fixed a) : P.Hol (P.shifted a) := by
  intro i j z hi hj
  have hc : A.Good (fun _ => a i j z.val) z.val := analyticAt_const
  apply (good_sub (ha i j z hi hj) hc).congr
  filter_upwards [h.near hi hj] with y he
  rw [Patches.shifted,he]

theorem Through.shifted (hd : P.Through ρ a k) (hρ : P.Unitary ρ)
    (h : P.Fixed a) : P.Through ρ (P.shifted a) k := by
  intro i j l z hi hj hl
  apply (hd i j l z hi hj hl).congr
  have he := (hd i j l z hi hj hl).at_zero (P.zero hi)
  filter_upwards [h.near hi hj,h.near hi hl,h.near hj hl,hρ.constant i j z hi hj]
    with y e f g h'
  simp only [delta,Patches.shifted,e,f,g,h']
  unfold delta at he
  linear_combination he

end Patches

end ANNS.ChapterIII.NormalJet
