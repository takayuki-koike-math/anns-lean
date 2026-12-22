module

public import ANNS.ChapterIII.JetCoefficients
public import ANNS.ChapterIII.JetUniformError
public import ANNS.ChapterIII.JetFiniteInduction

/-! # ANNS V.4.8. Formula (366) with a prescribed term of degree zero -/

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
variable {P B} {u : J → X → ℂ} {v : J → S → ℂ}

theorem Polynomial.expansion {f : X → ℂ} (h : P.Polynomial B i k f) :
    ∃ c : ℕ → ℕ → S → ℂ, Coeff.Valid B.atlas (P.U i) k c ∧
      ∀ x, f x = Coeff.eval k c (P.proj i x) (P.w i x) := by
  induction h with
  | @base v hv => exact ⟨_,Coeff.valid_constant hv 0,fun x => (Coeff.eval_constant 0 v (P.proj i x) (P.w i x)).symm⟩
  | @branch k v hv f g _ _ ih ig =>
    obtain ⟨c,hc,ec⟩ := ih
    obtain ⟨d,hd,ed⟩ := ig
    refine ⟨_,((Coeff.valid_constant hv (k+1)).add hc.shift).add hd.shift.dual,?_⟩
    intro y
    rw [Coeff.eval_add,Coeff.eval_add,Coeff.eval_dual,Coeff.eval_constant,
      hc.eval_shift,hd.eval_shift,← ec,← ed]

theorem Solution.coefficients (hs : P.Solution B ρ a k u)
    (he : ∀ i (z : S), z ∈ P.U i → u i z.val = v i z) :
    ∃ c : J → ℕ → ℕ → S → ℂ, (∀ i, Coeff.Valid B.atlas (P.U i) k (c i)) ∧
      (∀ i, EqOn (c i 0 0) (v i) (P.U i)) ∧
      ∀ i x, u i x = Coeff.eval k (c i) (P.proj i x) (P.w i x) := by
  choose c hc ec using fun i => (hs.poly i).expansion
  refine ⟨c,hc,?_,ec⟩
  intro i z hi
  rw [← he i z hi,ec,P.here hi,P.zero hi,Coeff.eval_zero]

theorem Solution.nice (hs : P.Solution B ρ a k u) (hi : z ∈ P.U i) :
    Nice A (u i) z.val :=
  (hs.poly i).nice hi

end Patches

end ANNS.ChapterIII.NormalJet
