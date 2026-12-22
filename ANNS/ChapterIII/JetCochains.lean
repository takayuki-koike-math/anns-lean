module

public import ANNS.ChapterIII.JetTransitionData
public import ANNS.ChapterIII.JetAnalyticOrder
public import ANNS.ChapterIII.FlatTransitionPrimitive

/-! # ANNS V.4.8. Holomorphic cochains closed to finite normal order -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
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

def delta (ρ a : J → J → X → ℂ) (i j l : J) (x : X) : ℂ :=
  ρ i j x * a j l x - a i l x + a i j x

def Hol (a : J → J → X → ℂ) : Prop :=
  ∀ i j (z : S), z ∈ P.U i → z ∈ P.U j → A.Good (a i j) z.val

def Vanish (a : J → J → X → ℂ) : Prop :=
  ∀ i j (z : S), z ∈ P.U i → z ∈ P.U j → a i j z.val = 0

def Through (ρ a : J → J → X → ℂ) (k : ℕ) : Prop :=
  ∀ i j l (z : S), z ∈ P.U i → z ∈ P.U j → z ∈ P.U l →
    DvdAt A (P.w i) (k+1) (delta ρ a i j l) z.val

def divided (a : J → J → X → ℂ) (i j : J) : X → ℂ :=
  P.quotient i (a i j)

variable {P}

theorem Hol.center_good (ha : P.Hol a) :
    FlatPrimitive.Holomorphic (A := B.atlas) P.U (center a) :=
  fun i j z hi hj => (ha i j z hi hj).comp (B.inclusion z)

theorem Through.closed (h : P.Through ρ a k) :
    FlatPrimitive.Cocycle P.U (center ρ) (center a) :=
  fun i j l z hi hj hl => (h i j l z hi hj hl).at_zero (P.zero hi)

theorem Through.solve [CompactSpace S] [T2Space S] {b : B.atlas.Pure n}
    (g : Fundamental.Metric b) (hg : g.Kahler) (hρ : P.Unitary ρ)
    (ha : P.Hol a) (h : P.Through ρ a k) :
    ∃ v, FlatPrimitive.Primitive B.atlas P.U (center ρ) (center a) v :=
  FlatPrimitive.lemma_4_7_scalar g hg P.cover hρ.flat (ha.center_good B) h.closed

theorem Hol.quotient (ha : P.Hol a) (hz : P.Vanish a)
    (hi : z ∈ P.U i) (hj : z ∈ P.U j) :
    A.Good (P.divided a i j) z.val ∧
      ∀ᶠ x in 𝓝 z.val, a i j x = P.w i x * P.divided a i j x := by
  apply P.quotient_spec hi (ha i j z hi hj)
  filter_upwards [(P.U i).isOpen.eventually_mem hi,(P.U j).isOpen.eventually_mem hj] with u e f
  exact hz _ _ u e f

theorem Hol.divided (ha : P.Hol a) (hz : P.Vanish a) : P.Hol (P.divided a) :=
  fun _ _ _ hi hj => (ha.quotient hz hi hj).1

theorem Hol.delta_good (ha : P.Hol a) (h : P.Unitary ρ) {l : J}
    (hi : z ∈ P.U i) (hj : z ∈ P.U j) (hl : z ∈ P.U l) :
    A.Good (delta ρ a i j l) z.val :=
  good_add (good_sub (good_mul (h.good hi hj) (ha j l z hj hl)) (ha i l z hi hl))
    (ha i j z hi hj)

end Patches

end ANNS.ChapterIII.NormalJet
