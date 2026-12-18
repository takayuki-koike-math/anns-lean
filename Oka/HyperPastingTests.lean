module

public import Oka.HyperReselectedChange
public import Oka.ResidueRankPasting

/-! Faithful comparison of ranks and exactness properties along a pasted analytic square. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 140000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {K L : CochainComplex.Plus (SheafOfModules.{0} X.R)}
open Hyper.Exchange Tensor ComplexStalk StalkModule Hyper.Terms DerivedCategory
attribute [local instance] StalkModule.structureAt
variable (f : X ⟶ Y)
variable (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
variable {f K}
variable (t : ProperTerms f K.obj)
open scoped Topology
open RelativeFlatness
variable {y : Y}
variable {d : T ⟶ W} {z : Z}
attribute [local instance] DerivedSections.additive
open CategoryTheory.Category
variable (p : ∀ r, ProperSupport f.base (K.obj.X r)) (l : ∀ r, Coherent X.R (K.obj.X r))
variable {m n : ℤ}
variable (s : IsPullback j g f k) (w : IsPullback d b g i)

variable (K n)

theorem hyperChange_chain :
    (Epi (hyperChange (w.paste_horiz s) K n) ↔
      Epi ((pull i).map (hyperChange s K n) ≫ hyperChange w (changed j K) n)) ∧
    (Mono (hyperChange (w.paste_horiz s) K n) ↔
      Mono ((pull i).map (hyperChange s K n) ≫ hyperChange w (changed j K) n)) ∧
    (IsIso (hyperChange (w.paste_horiz s) K n) ↔
      IsIso ((pull i).map (hyperChange s K n) ≫ hyperChange w (changed j K) n)) := by
  let e := (directCoh b.lift.σ n).map (changedCompose j d K).hom
  rw [← epi_comp_iff_of_isIso _ e,← mono_comp_iff_of_mono _ e,← isIso_comp_right_iff _ e]
  unfold e
  rw [hyperChange_paste s w,epi_comp_iff_of_epi,mono_comp_iff_of_isIso,isIso_comp_left_iff]
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

theorem hyperChange_chain_corank (x : D) :
    corank (hyperChange (w.paste_horiz s) K n) x =
      corank ((pull i).map (hyperChange s K n) ≫ hyperChange w (changed j K) n) x :=
  corank_iso _ _ (pullCompose k i (originalGroup f K n))
    ((directCoh b.lift.σ n).mapIso (changedCompose j d K)) (hyperChange_paste s w K n) x

variable [IsIso (hyperChange w (changed j K) n)]

theorem hyperChange_chain_iso :
    IsIso (hyperChange (w.paste_horiz s) K n) ↔ IsIso ((pull i).map (hyperChange s K n)) :=
  (hyperChange_chain K n s w).2.2.trans (isIso_comp_right_iff _ _)

theorem hyperChange_chain_epi :
    Epi (hyperChange (w.paste_horiz s) K n) ↔ Epi ((pull i).map (hyperChange s K n)) :=
  (hyperChange_chain K n s w).1.trans (epi_comp_iff_of_isIso _ _)

theorem hyperChange_chain_mono :
    Mono (hyperChange (w.paste_horiz s) K n) ↔ Mono ((pull i).map (hyperChange s K n)) :=
  (hyperChange_chain K n s w).2.1.trans (mono_comp_iff_of_mono _ _)

theorem hyperChange_chain_defect (x : D) :
    corank (hyperChange (w.paste_horiz s) K n) x =
      corank (hyperChange s K n) (i.base x) := by
  rw [hyperChange_chain_corank K n s w,corank_comp,corank_pull]
end Oka.Grauert.AnalyticSpace.Cohomology
