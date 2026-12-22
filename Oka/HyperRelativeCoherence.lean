module

public import Oka.HyperProperDegree

/-! Coherence on every Leray page and on the abutment filtration. It suffices that the composite be proper on the individual supports. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 145000
universe w w' w''
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable {Z : Type} [TopologicalSpace Z]
variable {L : TopCat.Sheaf RingCat.{0} (TopCat.of Z)}
variable {k : TopCat.of Y ⟶ TopCat.of Z} {η : Arrow S L k}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤} {e : ℂ →+* Coeff L ⊤}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c) (z : IsComplexSpace L e)
variable (m : ComplexMap σ d c) (u : ComplexMap η c e)
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable [HasDerivedCategory.{w''} (SheafOfModules.{0} L)]
variable [T2Space Y] (K : DerivedCategory.Plus (SheafOfModules.{0} R))

include a b z m u

theorem coherent_second (p : ∀ i, ProperSupport (f ≫ k) (coh K i))
    (s : ∀ i, SeparatedOnSupport f (coh K i)) (t : ∀ i, Coherent R (coh K i)) (x : ℤ × ℤ) :
    Coherent L (((relativeSequence σ η K).page 2).X x) := by
  let _ := b.analytic.locallyCompact
  have pf (i : ℤ) : ProperSupport f (coh K i) := proper_first (g := k) (p i)
  exact z.stable_coherent.second (direct η) ((direct σ).rightDerivedFunctorPlus.obj K)
    (fun i j => b.grauert_support z u (proper_degree (σ := σ) K p j)
      (a.hyper_on_support b m K pf s t j) i) x

theorem coherent_pages (p : ∀ i, ProperSupport (f ≫ k) (coh K i))
    (s : ∀ i, SeparatedOnSupport f (coh K i)) (t : ∀ i, Coherent R (coh K i)) (r : ℤ) (hr : 2 ≤ r) (x : ℤ × ℤ) :
    Coherent L (((relativeSequence σ η K).page r hr).X x) :=
  z.stable_coherent.pages _ (a.coherent_second b z m u K p s t) r hr x

theorem coherent_grades (p : ∀ i, ProperSupport (f ≫ k) (coh K i))
    (s : ∀ i, SeparatedOnSupport f (coh K i)) (t : ∀ i, Coherent R (coh K i))
    (l : ℤ) [K.IsGE l] (n q : ℤ) :
    Coherent L ((relativeLimit σ η K l n).gr q) :=
  z.stable_coherent.grades _ (a.coherent_second b z m u K p s t) q

theorem coherent_stages (p : ∀ i, ProperSupport (f ≫ k) (coh K i))
    (s : ∀ i, SeparatedOnSupport f (coh K i)) (t : ∀ i, Coherent R (coh K i))
    (l : ℤ) [K.IsGE l] (n q : ℤ) :
    Coherent L ((relativeLimit σ η K l n).obj q) :=
  z.stable_coherent.stages _ (a.coherent_second b z m u K p s t) q
end Oka.Grauert.Ringed.IsComplexSpace
