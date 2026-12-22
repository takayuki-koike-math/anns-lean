module

public import Oka.HyperTotalBounded

/-! Euler characteristic and finiteness for the actual total complex of a finite bicomplex of coherent sheaves with compact supports. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 159000
open scoped Topology
universe w w'
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {d : ℂ →+* Coeff R ⊤} {M N : SheafOfModules.{0} R}
attribute [local instance] DerivedSections.additive
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (ModuleCat.{0} (Coeff R ⊤))]
variable (a : IsComplexSpace R d)
variable [T2Space X]
open AnalyticSpace.Cohomology.Double
open Numeric
variable (K : HomologicalComplex₂ (SheafOfModules.{0} R) (.up ℤ) (.up ℤ))
variable {F : Finset (ℤ × ℤ)} (z : ∀ x ∉ F, IsZero ((K.X x.1).X x.2))
variable (t : ∀ i j, CompactCoherent ((K.X i).X j))

abbrev totalObject := DerivedCategory.Plus.Q.obj (totalPlus K z)

include a t

omit [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
    [HasDerivedCategory.{w'} (ModuleCat.{0} (Coeff R ⊤))] in
theorem total_terms (n : ℤ) : CompactCoherent ((totalPlus K z).obj.X n) :=
  (total_additive K z (chi_invariant a) t n).1

theorem total_finite :
    (∀ n, FiniteDimensional ℂ ↥(group (totalObject K z) d n)) ∧
      {n : ℤ | ¬ Subsingleton ↥(group (totalObject K z) d n)}.Finite := by
  obtain ⟨u,g⟩ := finite_upper (totalPlus K z) (totalPlus_finite K z)
  have b := (stable_compact a).terms (totalPlus K z) (total_terms a K z t)
  exact compact_complex _ a u (fun n => (b n).2) (fun n => (b n).1)

theorem total_euler :
    eulerChar (totalObject K z) d =
      ∑ x ∈ F, sign x.1 * sign x.2 * sheafChi d ((K.X x.1).X x.2) :=
  (terms_euler a _ (totalPlus_finite K z) (total_terms a K z t)).trans
    (total_invariant K z (chi_invariant a) t)

theorem total_characteristic :
    eulerChar (totalObject K z) d =
      weightSum sign (fun i => weightSum sign (fun j => sheafChi d ((K.X i).X j))) := by
  refine (terms_euler a _ (totalPlus_finite K z) (total_terms a K z t)).trans ?_
  apply box_invariant K (chi_invariant a) t (I := F.image Prod.fst) (J := F.image Prod.snd)
  intro i j e
  exact z (i,j) (fun v => e.elim (fun h => h (Finset.mem_image_of_mem _ v))
    (fun h => h (Finset.mem_image_of_mem _ v)))
end Oka.Grauert.Hyper
