module

public import Oka.AnalyticSpaceProjectionSplit
public import Oka.AnalyticSpacePureCriterion
public import Oka.AnalyticSpacePasteUniversal

/-! Universal base change in any degree is exactly the projection formula for all coherent coefficients on the original base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule Tensor BaseChange


namespace Projection
variable {W X Y Z : AnalyticSpace} {f : X ⟶ Y}
variable {N N' : SheafOfModules.{0} Y.R} {M : SheafOfModules.{0} X.R} (q : ℕ)

variable (h : ProperSupport f.base M) (m : Coherent X.R M)
include h m

theorem universal_mono :
    (∀ (Z : AnalyticSpace) (k : Z ⟶ Y), Mono (BaseChange.comparison f k q M)) ↔
    ∀ {N : SheafOfModules.{0} Y.R}, Coherent Y.R N → Mono (arrow f N M q) := by
  refine ⟨fun a _ n => of_split_mono q n (a _ _),fun a => ?_⟩
  apply (universal_mono_tests q h m).mpr
  intro D s i
  have p := proper_from_singleton i
  have e := UnitMap.finite_of_injective i p (fun _ _ _ => Subsingleton.elim _ _)
  exact (change_mono (FibreProduct.canonical f i) M q p e).mp (a (ProperImage.coherent i p))

theorem universal_epi :
    (∀ (Z : AnalyticSpace) (k : Z ⟶ Y), Epi (BaseChange.comparison f k q M)) ↔
    ∀ {N : SheafOfModules.{0} Y.R}, Coherent Y.R N → Epi (arrow f N M q) := by
  refine ⟨fun a _ n => of_split_epi q n (a _ _),fun a => ?_⟩
  apply (universal_epi_tests q h m).mpr
  intro D s i
  have p := proper_from_singleton i
  have e := UnitMap.finite_of_injective i p (fun _ _ _ => Subsingleton.elim _ _)
  exact (change_epi (FibreProduct.canonical f i) M q p e).mp (a (ProperImage.coherent i p))

theorem universal_iso :
    (∀ (Z : AnalyticSpace) (k : Z ⟶ Y), IsIso (BaseChange.comparison f k q M)) ↔
    ∀ {N : SheafOfModules.{0} Y.R}, Coherent Y.R N → IsIso (arrow f N M q) := by
  refine ⟨fun a _ n => of_split_iso q n (a _ _),fun a => ?_⟩
  apply (universal_iso_tests q h m).mpr
  intro D s i
  have p := proper_from_singleton i
  have e := UnitMap.finite_of_injective i p (fun _ _ _ => Subsingleton.elim _ _)
  exact (change_iso (FibreProduct.canonical f i) M q p e).mp (a (ProperImage.coherent i p))

theorem universal_split :
    CommutesUniversally f M q ↔
      ∀ {N : SheafOfModules.{0} Y.R} (n : Coherent Y.R N),
        IsIso (BaseChange.comparison f (Split.proj n) q M) := by
  refine ⟨fun a _ n => a _ _,fun a => (universal_iso q h m).mpr ?_⟩
  exact fun {_} n => of_split_iso q n (a n)

theorem universal_finite :
    CommutesUniversally f M q ↔
      ∀ (Z : AnalyticSpace) (k : Z ⟶ Y), IsProperMap k.base → FiniteOver k.base →
        IsIso (BaseChange.comparison f k q M) := by
  refine ⟨fun a _ k _ _ => a _ k,fun a => (universal_split q h m).mpr ?_⟩
  exact fun {_} n => a _ _ (Split.proper n) (finite_split n)
end Projection
end Oka.Grauert.AnalyticSpace
