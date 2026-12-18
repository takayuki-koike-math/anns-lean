module

public import Oka.HyperLerayLinear
public import Oka.BundleMapResidue
public import Oka.PointSupportExact

/-! Exactness at the analytic point and the natural identification of derived global sections there with a vector stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 153000
open AnalyticSpace BundleMap ComplexStalk CategoryTheory.Category
attribute [local instance] HasDerivedCategory.standard DerivedSections.additive
variable {X Y W Z : AnalyticSpace}

theorem point_ev_exact : (ev pt.R ⊤).PreservesHomology := by
  apply ((ev pt.R ⊤).exact_tfae.out 2 3).mp
  intro S h
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  apply Eq.symm
  apply LinearMap.exact_iff.mp
  have u (M : SheafOfModules.{0} pt.R) : PointSupported star M :=
    fun x _ => Subsingleton.elim x star
  intro x
  change action S.g ⊤ x = 0 ↔ ∃ y, action S.f ⊤ y = x
  constructor
  · intro hx
    obtain ⟨W,i,hp,t,ht⟩ := (Transfer.exact_iff S).mp h ⊤ x hx star trivial
    obtain ⟨y,hy⟩ := ((u S.X₁).carries hp).sec_onto i t
    refine ⟨y,((u S.X₂).carries hp).sec_injective i ?_⟩
    rw [← action_res,hy,ht]
  · rintro ⟨y,rfl⟩
    exact action_null S.zero y

def pointVector : ev pt.R ⊤ ⋙ ModuleCat.restrictScalars.{0} pt.scalars ≅ vectorStalk star :=
  NatIso.ofComponents
    (fun M => (sectionsEquiv pt.scalars (M := M) (p := star)
      (fun x _ => Subsingleton.elim x star)).toModuleIso)
    (by
      intro M N a
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (morph_germ pt.scalars a (show star ∈ (⊤ : Opens pt) from trivial) x).symm)

def pointEvaluation (n : ℤ) :
    groupFunctor pt.scalars n ≅ DerivedCategory.Plus.homologyFunctor
      (SheafOfModules.{0} pt.R) n ⋙ vectorStalk star := by
  let _ := point_ev_exact
  exact Functor.isoWhiskerRight (exactEvaluation (ev pt.R ⊤) n)
    (ModuleCat.restrictScalars pt.scalars) ≪≫
      Functor.isoWhiskerLeft _ pointVector
end Oka.Grauert.AnalyticSpace.Cohomology
