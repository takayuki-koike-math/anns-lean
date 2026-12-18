module

public import Oka.FormalFreeRank

/-! Simultaneous detection in all degrees from any one proper ideal and the resulting analytic exceptional locus. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalFree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower StalkRing CompletedAction LocalRank
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (d : ℂ →+* Coeff R ⊤) {P Q : Ideals S} (l : Local P)
variable {M : SheafOfModules.{0} R} {n m : ℕ}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
variable {I : Type} [Fintype I] (hj : P p ≠ ⊤)

variable (hc : (D.map ⊤).comp c = b.scalars)
variable (hr : Coherent S (SheafOfModules.unit S))
include c a b hf hM

include hj in
theorem regular :
    p ∉ ImageRank.singular u M ↔ ∀ q, ∃ r, Rank u q p d l M r := by
  simp only [ImageRank.outside u M p,rank_iff u _ c p d l a b hf hM hj]

include hj in
theorem simultaneous (t : ∀ q, ∃ r, Rank u q p d l M r) :
    ∃ (V : Opens Y) (_ : p ∈ V) (r : ℕ → ℕ) (m : ℕ),
      (∀ q ≥ m, r q = 0) ∧ ∀ y ∈ V, ∀ q,
        FreeNear (Parameter.image u M q) y (r q) ∧
          ∀ (Q : Ideals S) (k : Local Q), Rank u q y d k M (r q) := by
  obtain ⟨U,i,r,m,h,e⟩ := ImageRank.simultaneous u M p a b hf hM
    ((regular u c p d l a b hf hM hj).mpr t)
  exact ⟨U,i,r,m,h,fun y hy q => ⟨e y hy q,
    fun Q k => of_near u q c y d k a b hf hM (e y hy q)⟩⟩

include hc hr

theorem singular (Z : Y → Ideals S) (k : ∀ y, Local (Z y)) (e : ∀ y, Z y y ≠ ⊤) :
    AnalyticSubset B {y | ∃ q, ¬ ∃ r, Rank u q y d (k y) M r} := by
  have h (y : Y) (i : ℕ) := rank_iff u i c y d (k y) a b hf hM (e y)
  simp only [h]
  exact ImageRank.singular_analytic u M c a b hf hM hc hr

theorem nonfree (Z : Y → Ideals S) (k : ∀ y, Local (Z y)) (e : ∀ y, Z y y ≠ ⊤) :
    AnalyticSubset B {y | ¬ ∃ r, Rank u q y d (k y) M r} := by
  have h (y : Y) := rank_iff u q c y d (k y) a b hf hM (e y)
  simp only [h]
  exact LocalRank.nonfree D c _ b hc hr (grauert_on_support u a b hf hM q)
end Oka.Grauert.FormalFree
