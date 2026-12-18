module

public import Oka.AnalyticSpaceLinearChart
public import Oka.RingedBackAdjunction

/-! The analytic linear space of a coherent sheaf represents linear forms after arbitrary analytic pullback. No local freeness or reducedness is required. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan SplitExtension


namespace LinearSpace
variable {W X Y Z : AnalyticSpace}
variable {T S : AnalyticSpace} {M : SheafOfModules.{0} Y.R} {N : SheafOfModules.{0} X.R}
variable {U V : Opens Y}
variable (m : Coherent Y.R M) (n : Coherent X.R N)

def model (m : Coherent Y.R M) : (problem M).Model :=
  Problem.represent (descent M) (MatrixChart.local_models m)

abbrev space (m : Coherent Y.R M) : AnalyticSpace := (model m).source

def universal (m : Coherent Y.R M) : Form M (space m) := (model m).universal

abbrev projection (m : Coherent Y.R M) : space m ⟶ Y := (universal m).over

abbrev evaluation (m : Coherent Y.R M) : M ⟶ Target (projection m) := (universal m).map

def equivalence (m : Coherent Y.R M) (T : AnalyticSpace) : (T ⟶ space m) ≃ Form M T :=
  (model m).equivalence T

theorem apply_equivalence (g : T ⟶ space m) :
    equivalence m T g = (universal m).reindex g := rfl

theorem natural (g : T ⟶ space m) (f : S ⟶ T) :
    equivalence m S (f ≫ g) = (equivalence m T g).reindex f :=
  (problem M).comp f g (universal m)

def lift (m : Coherent Y.R M) (f : T ⟶ Y) (a : M ⟶ Target f) : T ⟶ space m :=
  (equivalence m T).symm ⟨f,a⟩

theorem lift_eq (f : T ⟶ Y) (a : M ⟶ Target f) :
    equivalence m T (lift m f a) = Form.mk f a := (equivalence m T).apply_symm_apply _

@[reassoc] theorem lift_projection (f : T ⟶ Y) (a : M ⟶ Target f) :
    lift m f a ≫ projection m = f := congrArg Form.over (lift_eq m f a)

theorem lift_injective (f : T ⟶ Y) : Function.Injective (lift m f) :=
  (equivalence m T).symm.injective.comp (Form.injective f)

theorem lift_comp (f : T ⟶ Y) (a : M ⟶ Target f) (g : S ⟶ T) :
    g ≫ lift m f a =
      lift m (g ≫ f) (a ≫ (direct f.lift.σ).map (Evaluated.unitMap g.lift.σ)) := by
  apply (equivalence m S).injective
  rw [natural,lift_eq,lift_eq]
  rfl

theorem lift_universal : lift m (projection m) (evaluation m) = 𝟙 (space m) := by
  apply (equivalence m _).injective
  rw [lift_eq]
  exact ((problem M).id (universal m)).symm

def overEquiv (m : Coherent Y.R M) (f : T ⟶ Y) :
    (M ⟶ Target f) ≃ {g : T ⟶ space m // g ≫ projection m = f} :=
  Equiv.ofBijective (fun a => ⟨lift m f a,lift_projection m f a⟩) (by
    constructor
    · exact fun _ _ e => lift_injective m f (congrArg Subtype.val e)
    rintro ⟨g,e⟩
    obtain ⟨a,h⟩ := Form.over_eq f (equivalence m _ g) e.symm
    exact ⟨a,Subtype.ext ((equivalence m _).injective ((lift_eq m _ _).trans h))⟩)

def pullEquiv (m : Coherent Y.R M) (f : T ⟶ Y) :
    ((Ringed.back f.lift.σ).obj M ⟶ SheafOfModules.unit T.R) ≃
      {g : T ⟶ space m // g ≫ projection m = f} :=
  ((Ringed.adjunction f.lift.σ).homEquiv _ _).trans (overEquiv m f)

abbrev zero (m : Coherent Y.R M) := lift m (𝟙 Y) 0

@[reassoc] theorem zero_projection : zero m ≫ projection m = 𝟙 Y :=
  lift_projection _ _ _
end LinearSpace
end Oka.Grauert.AnalyticSpace
