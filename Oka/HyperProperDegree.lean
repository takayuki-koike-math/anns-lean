module

public import Oka.HyperRelativePush
public import Oka.HyperDirectSequence

/-! Properness over a further base in each cohomological degree, without local boundedness of the complex. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 124000
universe w w'
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable {Z : Type} [TopologicalSpace Z]
variable {k : TopCat.of Y ⟶ TopCat.of Z}
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable (K : DerivedCategory.Plus (SheafOfModules.{0} R))

omit [HasDerivedCategory (SheafOfModules.{0} R)] [HasDerivedCategory (SheafOfModules.{0} S)] in
theorem SupportFamily.test (S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)) (B : SupportFamily Y) :
    ExactMiddle (fun M : SheafOfModules.{0} S => B.accepts (moduleSupport M)) where
  zero e := by rw [Leray.zero_support.mp e]; exact B.empty
  of_iso e h := by rw [Locality.support_iso e]; exact h
  exact T e a b := by
    apply B.subset (B.union a b) (support_closed _)
    intro y hy
    by_contra u
    exact Reduction.exact_support e (fun i => u (Or.inl i)) (fun i => u (Or.inr i)) hy

theorem proper_degree [T2Space Y] [LocallyCompactSpace Y]
    (p : ∀ i, ProperSupport (f ≫ k) (coh K i)) (n : ℤ) :
    ProperSupport k ((derivedH (direct σ) n).obj K) := by
  obtain ⟨l,e⟩ := K.property
  let _ := (DerivedCategory.Plus.isGE_ι_obj_iff K l).mp e
  apply ((properFamily k).test S).diagonal (direct σ) K l n
  intro i _ _
  have u : IsProperMap (fun x : moduleSupport (coh K i) => k (f x.val)) := p i
  exact closed_restrict (proper_second u) (support_closed _)
    (support_direct σ (proper_first u) _)
end Oka.Grauert.Hyper
