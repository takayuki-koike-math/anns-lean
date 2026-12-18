module

public import Oka.HyperMiddleFinite
public import Oka.HyperCollapse
public import Oka.DerivedSectionsVanishing
public import Oka.RingedDimensionCompact
public import Oka.LinearBoundary

/-! Hypercohomology from the derived global sections functor. The scalar action agrees with sheaf cohomology on objects in degree zero. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
open scoped Topology
universe w w'
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {d : ℂ →+* Coeff R ⊤} {M N : SheafOfModules.{0} R}
attribute [local instance] DerivedSections.additive
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable (K : DerivedCategory.Plus (SheafOfModules.{0} R))
variable [HasDerivedCategory.{w'} (ModuleCat.{0} (Coeff R ⊤))]

variable (R) in
abbrev sections (n : ℤ) :=
  derivedH (ev R ⊤) n

abbrev group (d : ℂ →+* Coeff R ⊤) (n : ℤ) : ModuleCat.{0} ℂ :=
  (ModuleCat.restrictScalars d).obj ((sections R n).obj K)

def ordinary (d : ℂ →+* Coeff R ⊤) (M : SheafOfModules.{0} R) (q : ℕ) :
    let _ := complexModule d M q
    ↥((ModuleCat.restrictScalars d).obj ((derived R ⊤ q).obj M)) ≃ₗ[ℂ] (under M).H q := by
  let _ := complexModule d M q
  refine { DerivedSections.equiv M q with map_smul' := ?_ }
  intro z x
  exact compare_smul (injectiveResolution M) q (d z) x

def groupSingle (d : ℂ →+* Coeff R ⊤) (M : SheafOfModules.{0} R) (q : ℕ) :
    let _ := complexModule d M q
    ↥(group ((DerivedCategory.Plus.singleFunctor (SheafOfModules.{0} R) 0).obj M) d q) ≃ₗ[ℂ]
      (under M).H q :=
  let _ := complexModule d M q
  ((ModuleCat.restrictScalars d).mapIso (singleIso (ev R ⊤) M q)).toLinearEquiv.trans
    (ordinary d M q)
end Oka.Grauert.Hyper
