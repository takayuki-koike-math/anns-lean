module

public import Oka.TopDegreeThickCriterion
public import Oka.LeraySupport

/-! Finite-dimensionality and vanishing of the global cohomology group in terms of actual fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 140000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

open AnalyticDimension
variable {n d : ℕ} {y : Y} {E : Set Y}
variable (S : IsStein Y.A) (h : ProperSupport f.base M) (m : Coherent X.R M)

include S h m

theorem global_finite (q : ℕ) :
    FiniteDimensional ℂ ↥(Cohomology.H X M q) ↔ (moduleSupport ((image f q).obj M)).Finite := by
  let _ := Serre.sectionsModule Y.scalars ((image f q).obj M)
  have a := Leray.finite_sections_iff Y.T Y.scalars Y.atlas (RingHom.ext Y.reduce_constant)
    S (on_support f h m q)
  let e := leray S h m q
  exact Iff.trans ⟨fun _ => Module.Finite.equiv e,fun _ => Module.Finite.equiv e.symm⟩ a

variable (u : Bound f M q)
include u

omit S in
theorem locus_eq : {y | Nontrivial ↥(Cohomology.group f M q y)} =
    moduleSupport ((image f q).obj M) :=
  Set.ext fun y => (nonvanishing h m (u y)).symm

theorem finite_locus :
    FiniteDimensional ℂ ↥(Cohomology.H X M q) ↔
      {y | Nontrivial ↥(Cohomology.group f M q y)}.Finite := by
  rw [locus_eq h m u,global_finite S h m q]

theorem global_zero : Subsingleton ↥(Cohomology.H X M q) ↔
    ∀ y : Y, Subsingleton ↥(Cohomology.group f M q y) := by
  have e : Subsingleton ↥(Cohomology.H X M q) ↔ moduleSupport ((image f q).obj M) = ∅ :=
    Leray.empty_iff q f.lift X.atlas Y.atlas S h m
  rw [e,← locus_eq h m u]
  simp only [Set.eq_empty_iff_forall_notMem,Set.mem_ofPred_eq,not_nontrivial_iff_subsingleton]

theorem finite_via_thick :
    FiniteDimensional ℂ ↥(Cohomology.H X M q) ↔
      ∃ E : Set Y, E.Finite ∧ ∃ r : E → ℕ, Function.Bijective (toThick f M q r) := by
  rw [global_finite S h m q]
  constructor
  · intro t
    exact ⟨_,t,(exists_recovery S h m (finite_isolated t) (fun y _ => u y)).mpr Subset.rfl⟩
  rintro ⟨E,t,l⟩
  exact t.subset ((exists_recovery S h m (finite_isolated t) (fun y _ => u y)).mp l)
end Oka.Grauert.AnalyticSpace.TopDegree
