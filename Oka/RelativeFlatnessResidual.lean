module

public import Oka.RelativeFlatnessGeneric

/-! The nonflat parameter set is meagre even for nonproper maps. Generic flatness includes generic local freeness for the identity. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.RelativeFlatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk StalkRing StalkModule Forster Presentation Depth RegularSequence AnalyticDimension FibreDimension
open scoped ENat
variable {X Y Z W : AnalyticSpace} {x : X} {y : Y} {f : X ⟶ Y}
variable {M L N K : SheafOfModules.{0} X.R} {n d k : ℕ} {U V : Opens X}
variable {I J : Type} [Fintype I] [Fintype J]
attribute [local instance] StalkModule.structureAt
variable {r : ℕ} {s : Fin r → Y.A.Global}

theorem bad_meagre (f : X ⟶ Y) (m : Coherent X.R M)
    (h : ∀ y : Y, IsReduced (Y.LocalRing y)) :
    IsMeagre (badBase f M) := by
  have t := (dense_flat f m h).interior_compl
  rw [compl_compl] at t
  apply meagre_of_sigmaCompact _ t
  rw [bad_image]
  exact IsSigmaCompact.image f.base.hom.continuous
    (isSigmaCompact_iff_sigmaCompactSpace.mpr (analytic f m).closed.sigmaCompactSpace)

theorem identity_iff (M : SheafOfModules.{0} X.R) (x : X) :
    FlatOver (AnalyticSpace.identity X).lift M X.scalars x ↔ LocalRank.FlatAt X.T X.scalars M x := by
  have e : (AnalyticSpace.identity X).stalkMap x = RingHom.id (X.LocalRing x) := RingHom.ext (identity_at x)
  unfold FlatOver
  dsimp only
  change @Module.Flat (X.LocalRing x) (G X.scalars M x) _ _ (Module.compHom _ ((AnalyticSpace.identity X).stalkMap x)) ↔ _
  rw [e]

theorem nonfree_meagre (m : Coherent X.R M) (c : ∀ x : X, IsReduced (X.LocalRing x)) :
    IsMeagre (nonfree M) := by
  refine IsMeagre.mono ?_ (bad_meagre (𝟙 X) m c)
  intro x l
  exact (bad_iff _ _ _).mpr ⟨x,rfl,fun z => (nonfree_near m x).mp l
    ((LocalRank.flat_iff X.T X.scalars M x X.atlas m).mp ((identity_iff M x).mp z))⟩

theorem morphism_meagre (f : X ⟶ Y) (h : ∀ y : Y, IsReduced (Y.LocalRing y)) :
    IsMeagre (f.base '' {x | ¬BaseChange.FlatAt f x}) := by
  have t := bad_meagre f (show Coherent X.R (BaseChange.functions X) from X.coherent) h
  simpa only [bad_image,nonflat,← BaseChange.flat_structure] using t

theorem generic_morphism (p : IsProperMap f.base) (h : ∀ y : Y, IsReduced (Y.LocalRing y)) :
    AnalyticSubset Y.A (f.base '' {x | ¬BaseChange.FlatAt f x}) ∧
      Dense (f.base '' {x | ¬BaseChange.FlatAt f x})ᶜ :=
  ⟨remmert f.hol X.atlas Y.atlas p (morphism f),dense_of_mem_residual (morphism_meagre f h)⟩
end Oka.Grauert.AnalyticSpace.RelativeFlatness
