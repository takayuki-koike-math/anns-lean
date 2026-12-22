import ANNS.ChapterIII.FlatLinePrimitive
import ANNS.ChapterIII.JetPrimitive

/-! Two applications of the ANNS v0.85.0 library, corresponding to V.4.7–8. -/

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
namespace ANNS.ChapterIII

section Flat
open ANNS ANNS.ChapterII ComplexGeometry HolBundle Presentation Dolbeault ComplexTangent
open FlatPrimitive Atlas
open scoped Bundle ContDiff Manifold Topology Matrix
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : Atlas X} {n : ℕ} {b : A.Pure n}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (Bundle.TotalSpace (H 1) V)] {P : Presentation A V 1}
    {J : Type} {U : J → Opens X} {l : J → P.I} {a : J → J → X → ℂ}

-- V.4.7. Read the smoothness and the coboundary identity in the chosen frames.
example (g : Fundamental.Metric b) (hg : g.Kahler) (u : P.IsUnitaryFlat)
    (cover : iSup U = ⊤) (hl : ∀ i, U i ≤ P.U (l i))
    (ha : FlatPrimitive.Holomorphic (A := A) U a)
    (hc : FlatPrimitive.Cocycle U (fun i j => factor P (l i) (l j)) a) :
    letI := b.charted
    ∃ h : J → X → ℂ, (∀ i, A.PluriharmonicOn (h i) (U i)) ∧
      (∀ i x, x ∈ U i → ContMDiffAt 𝓘(ℝ,H n) 𝓘(ℝ,ℂ) ∞ (h i) x) ∧
      ∀ i j x, x ∈ U i → x ∈ U j → factor P (l i) (l j) x * h j x - h i x = a i j x := by
  let _ := b.charted
  obtain ⟨h, hh⟩ := lemma_4_7 g hg u cover hl ha hc
  exact ⟨h, hh.1, fun i _ hx => hh.smooth b i hx, hh.2⟩
end Flat

section Jet
open ANNS ANNS.ChapterII ComplexGeometry ComplexTangent Atlas Set NormalJet NormalJet.Patches
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {n m k : ℕ} {J : Type} {B : IsSubmanifold A S} {P : Patches A S J n}
    {ρ t a : J → J → X → ℂ} {v : J → S → ℂ}
    [T2Space S] [CompactSpace S] {b : B.atlas.Pure n}

-- V.4.8. Keep the prescribed constant coefficient and read the uniform error bound.
example (G : Fundamental.Metric b) (hG : G.Kahler)
    (ht : P.Unitary t) (ho : P.Order t m) (hk : k ≤ m)
    (hρ : P.Unitary ρ) (ha : P.Hol a) (hd : P.Through ρ a k)
    (hv : FlatPrimitive.Primitive B.atlas P.U (center ρ) (center a) v) :
    ∃ u c, P.Conclusion B ρ a k v u c ∧ (∀ i, EqOn (c i 0 0) (v i) (P.U i)) ∧
      ∀ i j (K : Set S), IsCompact K → K ⊆ P.U i → K ⊆ P.U j →
        ∃ C : ℝ, 0 < C ∧ ∃ T : Set X, IsOpen T ∧ Subtype.val '' K ⊆ T ∧
          ∀ y ∈ T, ‖residual ρ a u i j y‖ ≤ C * ‖P.w i y‖ ^ (k+1) := by
  obtain ⟨u, c, h⟩ := lemma_4_8_prescribed G hG ht ho hk hρ ha hd hv
  exact ⟨u, c, h, h.prescribed, h.bound⟩
end Jet

#print axioms ANNS.ChapterIII.FlatPrimitive.lemma_4_7
#print axioms ANNS.ChapterIII.NormalJet.Patches.lemma_4_8
#print axioms ANNS.ChapterIII.NormalJet.Patches.lemma_4_8_prescribed
end ANNS.ChapterIII
