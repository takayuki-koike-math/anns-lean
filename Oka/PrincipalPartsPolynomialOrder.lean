module

public import Oka.PrincipalPartsPolynomial

/-! Analytic upper loci for the polynomial degree and the lexicographically ordered degree and multiplicity. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.PrincipalParts
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 95000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing ComplexStalk RegularSequence BaseChange FibreDimension HilbertSamuel
variable {W X Y Z U V : AnalyticSpace}
variable {f : X ⟶ Y} {p q : W ⟶ X} {s : X ⟶ W}
variable {j : U ⟶ W} {g : U ⟶ pt} {a : U ⟶ X} {x : X} {y : Y} {z : U}
variable {M L : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} W.R}
variable {n d k : ℕ}
variable {H : X → ℕ → ℕ} {K E : Set X}

theorem AnalyticOrder.reindex {α β : Type} [PartialOrder α] [PartialOrder β] {A : X → α}
    (a : AnalyticOrder (X := X) A) (g : α → β)
    (l : ∀ x y : X, A x ≤ A y → g (A x) ≤ g (A y)) :
    AnalyticOrder (X := X) (fun x => g (A x)) := by
  constructor
  · intro L c
    rw [← Set.image_image]
    exact (a.finite c).image g
  intro x
  let P := fun b => ∃ u : X, g (A x) ≤ g (A u) ∧ A u ≤ b
  have p : Monotone P := by
    rintro _ _ t ⟨z,v,e⟩
    exact ⟨z,v,e.trans t⟩
  have e : {z | g (A x) ≤ g (A z)} = {z | P (A z)} := by
    ext z
    exact ⟨fun t => ⟨z,t,le_rfl⟩,fun ⟨u,v,h⟩ => v.trans (l u z h)⟩
  rw [e]
  exact a.increasing _ p

def degreePair (b : ℕ → ℕ) : Lex (ℕ × ℕ) :=
  toLex ((poly b).natDegree,HilbertSamuel.multiplicity b)

theorem Profile.pair_order (a : Profile (X := X) H) :
    AnalyticOrder (X := X) (fun x => degreePair (H x)) := by
  refine a.order.reindex degreePair (fun x y l => ?_)
  have h := Eventually.of_forall (f := atTop) (show ∀ n, H x n ≤ H y n from l)
  rw [degreePair,degreePair,Prod.Lex.toLex_le_toLex]
  rcases ((a.law x).degree_le (a.law y) h).lt_or_eq with t|t
  · exact .inl t
  exact .inr ⟨t,(a.law x).multiplicity_le (a.law y) h t⟩

theorem Profile.degree_order (a : Profile (X := X) H) :
    AnalyticOrder (X := X) (fun x => (poly (H x)).natDegree) :=
  a.pair_order.reindex (fun t => (ofLex t).1) (fun _ _ h => Prod.Lex.monotone_fst _ _ h)

theorem Profile.degree_locus (a : Profile (X := X) H) (d : ℕ) :
    AnalyticSubset X.A {x | d ≤ (poly (H x)).natDegree} :=
  a.degree_order.increasing (fun k => d ≤ k) (fun _ _ t h => le_trans h t)

theorem Profile.multiplicity_locus (a : Profile (X := X) H) (d r : ℕ) :
    AnalyticSubset X.A {x | toLex (d,r) ≤ degreePair (H x)} :=
  a.pair_order.increasing (fun k => toLex (d,r) ≤ k) (fun _ _ t h => le_trans h t)
end Oka.Grauert.AnalyticSpace.PrincipalParts
