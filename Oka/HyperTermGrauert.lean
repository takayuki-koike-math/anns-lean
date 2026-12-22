module

public import Oka.HyperTermPropagation
public import Oka.HyperGrauert

/-! Coherence of all pages and filtration pieces of the termwise spectral sequence for holomorphic direct image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 164000
universe w w'
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c) (m : ComplexMap σ d c)
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable (K : CochainComplex.Plus (SheafOfModules.{0} R)) (l : ℤ)

variable (p : ∀ i, ProperSupport f (K.obj.X i))
  (s : ∀ i, SeparatedOnSupport f (K.obj.X i)) (t : ∀ i, Coherent R (K.obj.X i))
include a b m p s t

theorem term_pages (r : ℤ) (hr : 1 ≤ r) (x : ℤ × ℤ) :
    Coherent S (((Terms.first (direct σ) K l).page r hr).X x) :=
  Terms.pages _ _ _ b.stable_coherent
    (fun i q => a.grauert_on_support b m (p i) (s i) (t i) q) _ _ _

theorem term_filtration [K.obj.IsStrictlyGE l] (n q : ℤ) :
    Coherent S ((Terms.convergence (direct σ) K l n).obj q) ∧
      Coherent S ((Terms.convergence (direct σ) K l n).gr q) :=
  Terms.filtration _ _ _ b.stable_coherent
    (fun i u => a.grauert_on_support b m (p i) (s i) (t i) u) n q

theorem term_grauert (n : ℤ) :
    Coherent S ((derivedH (direct σ) n).obj (DerivedCategory.Plus.Q.obj K)) := by
  obtain ⟨j,h⟩ := K.property
  have g := Terms.target (direct σ) K j b.stable_coherent
    (fun i u => a.grauert_on_support b m (p i) (s i) (t i) u) (n-j)
  rw [sub_add_cancel] at g
  exact g

omit p s in
theorem term_proper [T2Space X] (hf : IsProperMap f) (n : ℤ) :
    Coherent S ((derivedH (direct σ) n).obj (DerivedCategory.Plus.Q.obj K)) :=
  a.term_grauert b m K (fun _ => properSupport_of_proper hf _)
    (fun _ _ _ _ _ _ e => disjoint_nhds_nhds.mpr e) t n
end Oka.Grauert.Ringed.IsComplexSpace
