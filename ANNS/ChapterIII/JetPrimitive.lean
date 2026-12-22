module

public import ANNS.ChapterIII.JetOrderEstimate
public import ANNS.ChapterIII.JetNormalExpansion

/-! # ANNS V.4.8. Pluriharmonic coefficients in a finite normal jet -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2310000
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
variable {B P} {v : J → S → ℂ}

/-- Neighborhoods may be shrunk along the center. The coefficient bound and
the uniform error on compact subpatches use the original normal coordinate. -/
structure Conclusion (P : Patches A S J n) (B : IsSubmanifold A S)
    (ρ a : J → J → X → ℂ) (k : ℕ) (v : J → S → ℂ)
    (u : J → X → ℂ) (c : J → ℕ → ℕ → S → ℂ) : Prop where
  smooth : ∀ i (z : S), z ∈ P.U i → Nice A (u i) z.val
  coefficients : ∀ i, Coeff.Valid B.atlas (P.U i) k (c i)
  prescribed : ∀ i, EqOn (c i 0 0) (v i) (P.U i)
  polynomial : ∀ i x, u i x = Coeff.eval k (c i) (P.proj i x) (P.w i x)
  solution : P.Solution B ρ a k u
  bound : ∀ i j (K : Set S), IsCompact K → K ⊆ P.U i → K ⊆ P.U j →
    ∃ C : ℝ, 0 < C ∧ ∃ T : Set X, IsOpen T ∧ Subtype.val '' K ⊆ T ∧
      ∀ y ∈ T, ‖residual ρ a u i j y‖ ≤ C * ‖P.w i y‖ ^ (k+1)

variable [T2Space S] [CompactSpace S] {b : B.atlas.Pure n}
    (G : Fundamental.Metric b) (hG : G.Kahler)

include hG in
theorem lemma_4_8_prescribed (ht : P.Unitary t) (ho : P.Order t m) (hk : k ≤ m)
    (hρ : P.Unitary ρ) (ha : P.Hol a) (hd : P.Through ρ a k)
    (hv : FlatPrimitive.Primitive B.atlas P.U (center ρ) (center a) v) :
    ∃ u c, P.Conclusion B ρ a k v u c := by
  obtain ⟨u,hu,e⟩ := prescribed G hG ht ho hk hρ ha hd hv
  obtain ⟨c,hc,hv',hc'⟩ := hu.coefficients e
  exact ⟨u,c,fun i _ hi => hu.nice hi,hc,hv',hc',hu,
    fun _ _ _ h i j => hu.uniform h i j⟩

include hG in
theorem lemma_4_8 (ht : P.Unitary t) (ho : P.Order t m) (hk : k ≤ m)
    (hρ : P.Unitary ρ) (ha : P.Hol a) (hd : P.Through ρ a k) :
    ∃ v u c, FlatPrimitive.Primitive B.atlas P.U (center ρ) (center a) v ∧
      P.Conclusion B ρ a k v u c := by
  obtain ⟨v,hv⟩ := hd.solve B G hG hρ ha
  obtain ⟨u,c,hc⟩ := lemma_4_8_prescribed G hG ht ho hk hρ ha hd hv
  exact ⟨v,u,c,hv,hc⟩

include hG in
theorem lemma_4_8_estimate (ht : P.Unitary t) (ho : P.Order t m) (hk : k ≤ m)
    (hρ : P.Unitary ρ) (ha : P.Hol a) (hd : P.DefectBound ρ a k) :
    ∃ v u c, FlatPrimitive.Primitive B.atlas P.U (center ρ) (center a) v ∧
      P.Conclusion B ρ a k v u c :=
  lemma_4_8 G hG ht ho hk hρ ha (hd.through hρ ha)

end Patches

end ANNS.ChapterIII.NormalJet
