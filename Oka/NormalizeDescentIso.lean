module

public import Oka.NormalizeDescentSections
public import Oka.SteinFactorUniqueness

/-! The structure morphism is invertible precisely when functions descend everywhere. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}

theorem iso_of_descends (t : Function.Surjective j) (d : ∀ x, DescendsAt u x) :
    IsIso u.ringMap := by
  have : ∀ V, IsIso (u.ringMap.hom.app V) :=
    fun V => (ConcreteCategory.isIso_iff_bijective _).mpr
      (sections_bijective (U := V.unop) t (fun x _ => d x))
  have : IsIso ((CategoryTheory.sheafToPresheaf _ _).map u.ringMap) :=
    NatIso.isIso_of_isIso_app u.ringMap.hom
  exact isIso_of_reflects_iso u.ringMap (CategoryTheory.sheafToPresheaf _ _)

theorem descends_of_full (u : Grauert.Map B A j) (c : IsClosedMap j)
    (e : SteinFactor.FullPull B A j) (p : X) : DescendsAt u p := by
  apply descendsAt_of_surjective c
  apply (local_surjective (pullUnit u)).mpr
  intro U hp s
  obtain ⟨a,l⟩ := e.lift U s
  refine ⟨U,le_rfl,hp,a,?_⟩
  have b : pull u.ringMap U a = s := B.ext fun y => (u.ev a y).trans (l y).symm
  rw [rst_id]
  exact b

theorem structure_iso_iff (u : Grauert.Map B A j) (t : Function.Surjective j)
    (c : IsClosedMap j) : IsIso u.ringMap ↔ ∀ x, DescendsAt u x := by
  constructor
  · intro h
    exact descends_of_full u c (SteinFactor.full_of_iso u t)
  exact iso_of_descends t
end Oka.Grauert.Normalize
