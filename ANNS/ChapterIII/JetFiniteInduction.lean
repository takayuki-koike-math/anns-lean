module

public import ANNS.ChapterIII.JetApproximation

/-! # ANNS V.4.8. Finite induction preserving a prescribed primitive on the center -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2670000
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
variable {P B} {f g : J → X → ℂ} {v : J → S → ℂ}
    {d e : J → J → X → ℂ}

theorem assemble (hv : FlatPrimitive.Primitive B.atlas P.U (center ρ) (center a) v)
    (hρ : P.Unitary ρ) (ht : P.Unitary t) (ho : P.Order t m) (hk : k+1 ≤ m)
    (hf : P.Solution B (twist ρ t) d k f)
    (hg : P.Solution B (twist (starEdge ρ) t) e k g)
    (he : ∀ i j (z : S), z ∈ P.U i → z ∈ P.U j →
      ∀ᶠ x in 𝓝 z.val, P.w i x * d i j x + conj (P.w i x * e i j x) =
        P.correction ρ a v i j x) :
    ∃ u, P.Solution B ρ a (k+1) u ∧ ∀ i (z : S), z ∈ P.U i → u i z.val = v i z := by
  let u := fun i x => v i (P.proj i x) + P.w i x * f i x + conj (P.w i x * g i x)
  refine ⟨u,⟨fun i => .branch (hv.1 i) (hf.poly i) (hg.poly i),?_⟩,?_⟩
  · intro i j z hi hj
    have h₁ := hf.raise hρ ht ho hk i j z hi hj
    have h₂ := hg.raise hρ.dual ht ho hk i j z hi hj
    apply (h₁.add h₂.conjugate).congr
    filter_upwards [he i j z hi hj] with y hy
    simp only [residual,starEdge,timesEdge,times,u,map_sub,map_mul,starRingEnd_self_apply]
    simp only [correction,map_mul] at hy
    linear_combination hy
  · intro i z hi
    simp only [u,P.zero hi,zero_mul,map_zero,add_zero,P.here hi]

variable [T2Space S] [CompactSpace S] {b : B.atlas.Pure n}

/-- The opening step of the induction may be any prescribed pluriharmonic
primitive, even if it was obtained on another cover and then restricted. -/
theorem prescribed (G : Fundamental.Metric b) (hG : G.Kahler)
    (ht : P.Unitary t) (ho : P.Order t m) (hk : k ≤ m)
    (hρ : P.Unitary ρ) (ha : P.Hol a) (hd : P.Through ρ a k)
    (hv : FlatPrimitive.Primitive B.atlas P.U (center ρ) (center a) v) :
    ∃ u, P.Solution B ρ a k u ∧ ∀ i (z : S), z ∈ P.U i → u i z.val = v i z := by
  induction k generalizing ρ a v with
  | zero =>
    refine ⟨P.lifted v,base_solution hρ ha hd hv,?_⟩
    intro i z hi
    exact congrArg (v i) (P.here hi)
  | succ k ih =>
    obtain ⟨d,e,ad,cd,ae,ce,he⟩ := split_divided B hρ ht ho hk ha hd hv
    obtain ⟨p,hp⟩ := cd.solve B G hG (hρ.divided ht) ad
    obtain ⟨q,hq⟩ := ce.solve B G hG (hρ.dual.divided ht) ae
    obtain ⟨f,hf,_⟩ := ih (Nat.le_of_succ_le hk) (hρ.divided ht) ad cd hp
    obtain ⟨g,hg,_⟩ := ih (Nat.le_of_succ_le hk) (hρ.dual.divided ht) ae ce hq
    exact assemble hv hρ ht ho hk hf hg he

theorem finite_solution (G : Fundamental.Metric b) (hG : G.Kahler)
    (ht : P.Unitary t) (ho : P.Order t m) (hk : k ≤ m)
    (hρ : P.Unitary ρ) (ha : P.Hol a) (hd : P.Through ρ a k) :
    ∃ u, P.Solution B ρ a k u := by
  obtain ⟨v,hv⟩ := hd.solve B G hG hρ ha
  obtain ⟨u,hu,_⟩ := prescribed G hG ht ho hk hρ ha hd hv
  exact ⟨u,hu⟩

end Patches

end ANNS.ChapterIII.NormalJet
