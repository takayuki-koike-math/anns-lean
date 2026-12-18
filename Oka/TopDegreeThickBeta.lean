module

public import Oka.TopDegreeThickGroup

/-! Surjectivity and exact kernel of top specialization to the nth thickened fibre. -/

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
variable {y : Y}
variable (h : ProperSupport f.base M) (m : Coherent X.R M)
variable (b : Bounded X.A (moduleSupport M ∩ Fiber f.base y) q)
include h m b
open BaseChange

theorem thick_change (n : ℕ) :
    IsIso (change ((thickPoint y n).isPullback f) q M) :=
  base_change h m _ fun z => by
    have t : (thickPoint y n).inclusion.base z = y := (thick_locus y n).le z.property
    rw [t]
    exact b

theorem specialize_data (n : ℕ) :
    Function.Surjective (specializeThick y n q f M) ∧
    ∀ x, specializeThick y n q f M x = 0 ↔
      FormalLifts.InPower Y.scalars y (maximal Y.T y) ((image f q).obj M) (n+1) x := by
  have := thick_change h m b n
  let a := morph (thickPoint y n).space.scalars (centre y n)
    (change ((thickPoint y n).isPullback f) q M)
  have j : Function.Injective a := ComplexStalk.injective _ _ _
  have s : Function.Surjective a := ComplexStalk.onto _ _ _
  refine ⟨s.comp (truncate_onto y n _),fun x => ?_⟩
  exact (map_eq_zero_iff a j).trans (truncate_kernel y n _ x)

omit h m b in
theorem post_equiv {U V T : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup T]
    [Module ℂ U] [Module ℂ V] [Module ℂ T] (e : V ≃ₗ[ℂ] T) (a : U →ₗ[ℂ] V) (P : U → Prop)
    (d : Function.Surjective a ∧ ∀ x, a x = 0 ↔ P x) :
    Function.Surjective (e.toLinearMap.comp a) ∧
      ∀ x, (e.toLinearMap.comp a) x = 0 ↔ P x :=
  ⟨e.surjective.comp d.1,fun x => (map_eq_zero_iff e e.injective).trans (d.2 x)⟩

theorem thick_data (n : ℕ) :
    Function.Surjective (thickBeta f M q y n) ∧
    ∀ x, thickBeta f M q y n x = 0 ↔
      FormalLifts.InPower Y.scalars y (maximal Y.T y) ((image f q).obj M) (n+1) x := by
  exact post_equiv (thickTarget f M q y n) (specializeThick y n q f M)
    (FormalLifts.InPower Y.scalars y (maximal Y.T y) ((image f q).obj M) (n+1))
    (specialize_data h m b n)
end Oka.Grauert.AnalyticSpace.TopDegree
