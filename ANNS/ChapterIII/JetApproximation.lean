module

public import ANNS.ChapterIII.JetSplitResidual
public import ANNS.ChapterIII.JetPolynomial

/-! # ANNS V.4.8. Multiplication restores the coefficient bundle at one higher order -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2550000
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

def residual (ρ a : J → J → X → ℂ) (f : J → X → ℂ) (i j : J) (x : X) : ℂ :=
  a i j x - (ρ i j x * f j x - f i x)

def Solves (ρ a : J → J → X → ℂ) (k : ℕ) (f : J → X → ℂ) : Prop :=
  ∀ i j (z : S), z ∈ P.U i → z ∈ P.U j →
    Remainder A (P.w i) z.val (k+1) (residual ρ a f i j)

def timesEdge (a : J → J → X → ℂ) (i j : J) (x : X) : ℂ :=
  P.w i x * a i j x

def times (f : J → X → ℂ) (i : J) (x : X) : ℂ := P.w i x * f i x

def lifted (v : J → S → ℂ) (i : J) := v i ∘ P.proj i

structure Solution (ρ a : J → J → X → ℂ) (k : ℕ) (f : J → X → ℂ) : Prop where
  poly : ∀ i, P.Polynomial B i k (f i)
  error : P.Solves ρ a k f

variable {B P} {f g : J → X → ℂ} {v : J → S → ℂ}

theorem Hol.first_order (ha : P.Hol a) (hz : P.Vanish a)
    (hi : z ∈ P.U i) (hj : z ∈ P.U j) :
    Remainder A (P.w i) z.val 1 (a i j) := by
  have he := ha.quotient hz hi hj
  exact (Remainder.smooth (Nice.of_good he.1)).step.congr (he.2.mono fun _ e => e.symm)

theorem base_solution (hρ : P.Unitary ρ) (ha : P.Hol a) (hd : P.Through ρ a 0)
    (hv : FlatPrimitive.Primitive B.atlas P.U (center ρ) (center a) v) :
    P.Solution B ρ a 0 (P.lifted v) := by
  obtain ⟨b,c,hb,zb,_,hc,zc,_,h⟩ := split_residual B hρ ha hd hv
  refine ⟨fun i => .base (hv.1 i),?_⟩
  intro i j z hi hj
  exact ((hb.first_order zb hi hj).add (hc.first_order zc hi hj).conjugate).congr
    (h i j z hi hj)

theorem Solution.raise (hs : P.Solution B (twist ρ t) a k f)
    (hρ : P.Unitary ρ) (ht : P.Unitary t) (ho : P.Order t m) (hk : k+1 ≤ m) :
    P.Solves ρ (P.timesEdge a) (k+1) (P.times f) := by
  intro i j z hi hj
  have hw : DvdAt A (P.w i) (m+1)
      (fun y => t i j y * P.w j y - P.w i y) z.val := ho i j z hi hj
  have hq : Nice A (fun y => -(twist ρ t i j y)) z.val :=
    .of_good ((hρ.divided ht).good hi hj).negative
  have he := (Remainder.of_dvdAt (Nice.of_good (P.good_w hi))
    (hw.lower (P.good_w hi) (Nat.succ_le_succ hk))).mul (hq.mul ((hs.poly j).nice hj))
  apply ((hs.error i j z hi hj).step.add he).congr
  filter_upwards [ht.inverse_near hi hj] with y hn
  simp only [timesEdge,residual,twist,times]
  field_simp
  ring

end Patches

end ANNS.ChapterIII.NormalJet
