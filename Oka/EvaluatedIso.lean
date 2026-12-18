module

public import Oka.EvaluatedExpansion

/-! A direct-image isomorphism on the full sheaf gives unique lifts of maps of sheaves, preserving point evaluations. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Evaluated
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {x y : X}
variable {U W : Opens X} {V D : Opens Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {σ : S ⟶ direct R f}
variable {e : Evaluated R} {b : Evaluated S}
variable {Z : Type} [TopologicalSpace Z] {H : TopCat.Sheaf RingCat.{0} (TopCat.of Z)}
variable {k : TopCat.of Y ⟶ TopCat.of Z} {c : Evaluated H}
variable {u : H ⟶ direct (direct R f) k}

theorem iso_iff (σ : S ⟶ direct R f) :
    IsIso σ ↔ ∀ P : Opens Y, Function.Bijective (pull σ P) := by
  constructor
  · intro h P
    refine Function.bijective_iff_has_inverse.mpr ⟨part (inv σ) P,?_,?_⟩
    · intro s
      exact congrArg (fun l : S ⟶ S => l.hom.app (op P) s) (IsIso.hom_inv_id σ)
    · intro s
      exact congrArg (fun l : direct R f ⟶ direct R f =>
        l.hom.app (op P) s) (IsIso.inv_hom_id σ)
  · intro h
    have : ∀ P, IsIso (σ.hom.app P) :=
      fun P => (ConcreteCategory.isIso_iff_bijective _).mpr (h P.unop)
    have : IsIso ((CategoryTheory.sheafToPresheaf _ _).map σ) :=
      NatIso.isIso_of_isIso_app σ.hom
    exact isIso_of_reflects_iso σ (CategoryTheory.sheafToPresheaf _ _)

theorem lifts_of_iso (h : IsIso σ) (u : H ⟶ direct (direct R f) k) :
    Lifts σ u :=
  ⟨fun U => ((iso_iff σ).mp h U).injective,fun P s =>
    ((iso_iff σ).mp h _).surjective (pull u P s)⟩

theorem Lifts.descends (l : Lifts σ u) (t : Function.Surjective f)
    (v : Values e b σ) (a : Values (f := f ≫ k) e c u) : Values b c l.arrow := by
  intro P s y
  obtain ⟨z,hz⟩ := t y.val
  obtain ⟨y,hy⟩ := y
  change f z = y at hz
  subst y
  let x : pre f (pre k P) := ⟨z,hy⟩
  exact (v _ _ x).symm.trans ((congrArg (e.ev x) (l.equation P s)).trans
    (a P s ⟨z,hy⟩))

theorem Lifts.unique (l : Lifts σ u) {m : H ⟶ direct S k}
    (d : ∀ P s, pull σ (pre k P) (pull m P s) = pull u P s) :
    m = l.arrow := by
  ext P s
  exact l.inj _ ((d P.unop s).trans (l.equation P.unop s).symm)
end Oka.Grauert.Evaluated
