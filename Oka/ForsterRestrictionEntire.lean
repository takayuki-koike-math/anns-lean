module

public import Oka.ForsterEntire
public import Oka.AnalyticSpaceSteinExtension

/-! Entire functions restrict surjectively to any closed analytic subspace, with values compatible with reduction. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace StalkRing RegularSequence SteinFactor AnalyticGerm
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {d : ℕ} {U W : Opens X} {V : Opens (Coordinates.space I)}

open Coordinates
variable (f : X ⟶ space I)

def restriction : entire I →+* Coeff X.R ⊤ :=
  (Transfer.pull f.lift.σ ⊤).comp (entireEquiv I).symm.toRingHom

theorem restriction_value (g : entire I) (x : X) :
    X.A.val (X.T.map ⊤ (restriction f g)) x = g.val (f.base x).val := by
  let a := (entireEquiv I).symm g
  refine (eval_germ X.T (show x ∈ (⊤ : Opens X) from trivial) _).symm.trans ?_
  have e := (congrArg (X.residue x) (pullAt_global f.lift x a)).symm.trans (f.residue x _)
  exact e.trans (((eval_germ (space I).T
    (show f.base x ∈ (⊤ : Opens (space I)) from trivial) a)).trans
      (congrFun (congrArg Subtype.val ((entireEquiv I).apply_symm_apply g)) (f.base x).val))

theorem restriction_surjective (h : ClosedImmersion f) :
    Function.Surjective (restriction f) :=
  (h.extend (euclidean_stein I)).comp (entireEquiv I).symm.surjective

theorem extend_entire (h : ClosedImmersion f) (s : Coeff X.R ⊤) :
    ∃ g : entire I, restriction f g = s ∧
      ∀ x : X, g.val (f.base x).val = X.A.val (X.T.map ⊤ s) x := by
  obtain ⟨g,rfl⟩ := restriction_surjective f h s
  exact ⟨g,rfl,fun x => (restriction_value f g x).symm⟩

def quotientEquiv (h : ClosedImmersion f) :
    (entire I ⧸ RingHom.ker (restriction f)) ≃+* Coeff X.R ⊤ :=
  RingHom.quotientKerEquivOfSurjective (restriction_surjective f h)
end Oka.Grauert.Forster
