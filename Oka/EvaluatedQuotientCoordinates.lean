module

public import Oka.EvaluatedOpenQuotient
public import Oka.EvaluatedExpansion

/-! The ambient quotient is locally identified by base coordinates and a generating tuple on the source. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Evaluated
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf
variable {L K X W : Type} [TopologicalSpace L] [TopologicalSpace K]
variable [TopologicalSpace X] [TopologicalSpace W]
variable {a : TopCat.of L ⟶ TopCat.of X} {q : TopCat.of L ⟶ TopCat.of K}
variable {p : TopCat.of X ⟶ TopCat.of W} {j : TopCat.of K ⟶ TopCat.of W}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {D : TopCat.Sheaf RingCat.{0} (TopCat.of K)}
variable {F : TopCat.Sheaf RingCat.{0} (TopCat.of L)}
variable {P Q : Opens W}
variable {α : R ⟶ direct F a} {w : q ≫ j = a ≫ p} {γ : D ⟶ direct F q}
variable {Y : Type} [TopologicalSpace Y] {B : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {k : TopCat.of W ⟶ TopCat.of Y} {l : TopCat.of K ⟶ TopCat.of Y}
variable {u : B ⟶ direct (direct R p) k} {b : B ⟶ direct D l}
variable {V : Opens Y} {I : Type} [Fintype I]
variable {s : I → Coeff (direct R p) (pre k V)}
variable {e : Evaluated R} {c : Evaluated B} {d : Evaluated (direct R p)}

theorem Expansion.equal_iff [T2Space W] (g : Expansion u V s)
    (v : Values d c u) (r : Values e d (𝟙 (direct R p))) (fin : FiniteOver k)
    (x y : pre p (pre k V)) :
    p x = p y ↔ k (p x) = k (p y) ∧ ∀ i, e.ev x (s i) = e.ev y (s i) := by
  let z : pre k V := ⟨p x,x.property⟩
  let t : pre k V := ⟨p y,y.property⟩
  have w (i : I) : e.ev x (s i) = d.ev z (s i) := r _ _ x
  have m (i : I) : e.ev y (s i) = d.ev t (s i) := r _ _ y
  constructor
  · intro h
    refine ⟨congrArg k h,fun i => ?_⟩
    exact (w i).trans ((congrArg (fun u : pre k V => d.ev u (s i))
      (show z = t from Subtype.ext h)).trans (m i).symm)
  · rintro ⟨h,b⟩
    exact congrArg Subtype.val (g.separates v fin z t h fun i =>
      (w i).symm.trans ((b i).trans (m i)))

theorem Expansion.identify [T2Space W] (g : Expansion u V s)
    (v : Values d c u) (r : Values e d (𝟙 (direct R p))) (fin : FiniteOver k)
    (hp : Topology.IsQuotientMap p) (hq : Topology.IsQuotientMap q)
    (ha : Topology.IsOpenEmbedding a) (src : range a = (pre p (pre k V) : Set X))
    (m : ∀ x, a x ∈ pre p (pre k V))
    (test : ∀ x y, q x = q y ↔ k (p (a x)) = k (p (a y)) ∧
      ∀ i, e.ev ⟨a x,m x⟩ (s i) = e.ev ⟨a y,m y⟩ (s i)) :
    ∃ j : TopCat.of K ⟶ TopCat.of W, Topology.IsOpenEmbedding j ∧ q ≫ j = a ≫ p ∧
      ∀ z, p z ∈ range j → z ∈ range a := by
  apply open_quotient ha hp hq
  · intro x z h
    rw [src]
    change p z ∈ pre k V
    rw [← h]
    exact m x
  · intro x y
    exact (test x y).trans (g.equal_iff v r fin ⟨a x,m x⟩ ⟨a y,m y⟩).symm
end Oka.Grauert.Evaluated
