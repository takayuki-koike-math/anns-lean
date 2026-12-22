module

public import ANNS.ChapterIII.JetPatches
public import ANNS.ChapterIII.FlatTransitions

/-! # ANNS V.4.8. Flat coefficients and order of the defining system along the center -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000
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

/-- Restriction of a scalar cochain to the center. -/
def center (ρ : J → J → X → ℂ) : J → J → S → ℂ :=
  fun i j z => ρ i j z.val

/-- For the induction only the transition germs at points of the center
are needed. -/
structure Unitary (ρ : J → J → X → ℂ) : Prop where
  flat : FlatPrimitive.Flat P.U (center ρ)
  constant : ∀ i j (z : S), z ∈ P.U i → z ∈ P.U j →
    ∀ᶠ x in 𝓝 z.val, ρ i j x = ρ i j z.val

def Order (t : J → J → X → ℂ) (m : ℕ) : Prop :=
  ∀ i j (z : S), z ∈ P.U i → z ∈ P.U j →
    ∃ d : X → ℂ, A.Good d z.val ∧ ∀ᶠ x in 𝓝 z.val,
      t i j x * P.w j x - P.w i x = P.w i x ^ (m+1) * d x

def twist (ρ t : J → J → X → ℂ) : J → J → X → ℂ :=
  fun i j x => ρ i j x * (t i j x)⁻¹

def starEdge (a : J → J → X → ℂ) : J → J → X → ℂ :=
  fun i j x => conj (a i j x)

variable {P}

theorem Unitary.chain (h : P.Unitary ρ) {l : J}
    (hi : z ∈ P.U i) (hj : z ∈ P.U j) (hl : z ∈ P.U l) :
    ∀ᶠ x in 𝓝 z.val, ρ i j x * ρ j l x = ρ i l x := by
  filter_upwards [h.constant i j z hi hj,h.constant j l z hj hl,h.constant i l z hi hl]
    with x a b c
  rw [a,b,c]
  exact h.flat.chain i j l z hi hj hl

theorem Unitary.good (h : P.Unitary ρ) (hi : z ∈ P.U i) (hj : z ∈ P.U j) :
    A.Good (ρ i j) z.val :=
  (show A.Good (fun _ => ρ i j z.val) z.val from analyticAt_const).congr
    ((h.constant i j z hi hj).mono fun _ e => e.symm)

theorem Unitary.dual (h : P.Unitary ρ) : P.Unitary (starEdge ρ) :=
  ⟨h.flat.dual,fun i j z hi hj =>
    (h.constant i j z hi hj).mono fun _ e => congrArg (conj : ℂ → ℂ) e⟩

theorem Unitary.divided (h : P.Unitary ρ) (g : P.Unitary t) : P.Unitary (twist ρ t) := by
  refine ⟨h.flat.tensor g.flat.inverse,?_⟩
  intro i j z hi hj
  filter_upwards [h.constant i j z hi hj,g.constant i j z hi hj] with x e f
  rw [twist,e,f]
  rfl

theorem Unitary.inverse_near (h : P.Unitary t) (hi : z ∈ P.U i) (hj : z ∈ P.U j) :
    ∀ᶠ x in 𝓝 z.val, t i j x ≠ 0 := by
  filter_upwards [h.constant i j z hi hj] with x e
  rw [e]
  exact h.flat.ne i j hi hj

theorem Unitary.inverse_good (h : P.Unitary t) (hi : z ∈ P.U i) (hj : z ∈ P.U j) :
    A.Good (fun x => (t i j x)⁻¹) z.val :=
  (show A.Good (fun _ => (t i j z.val)⁻¹) z.val from analyticAt_const).congr
    ((h.constant i j z hi hj).mono fun _ e => congrArg Inv.inv e.symm)

end Patches

end ANNS.ChapterIII.NormalJet
