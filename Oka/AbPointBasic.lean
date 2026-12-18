module

public import Oka.TraceOverStalkNaturality
public import Mathlib.Topology.Sheaves.Abelian

/-! Convenient additive stalk maps for sheaves of abelian groups, detecting maps pointwise. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AbPoint
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Cartan ClosedSupport
variable {Z : Type} [TopologicalSpace Z] {F G L D : AbSheaf Z}
variable (x : Z) (a : F ⟶ G) (b : G ⟶ L)

open TopCat.Presheaf

abbrev functor : AbSheaf Z ⥤ AddCommGrpCat.{0} :=
  TopCat.Sheaf.forget _ _ ⋙ stalkFunctor AddCommGrpCat (X := TopCat.of Z) x

theorem additivity : (functor x).Additive := by
  have h (Y : TopCat.{0}) (y : Y) :
      (TopCat.Sheaf.forget AddCommGrpCat.{0} Y ⋙ stalkFunctor AddCommGrpCat.{0} y).Additive :=
    inferInstance
  exact h (TopCat.of Z) x

theorem colimits : PreservesFiniteColimits (functor x) := by
  have h (Y : TopCat.{0}) (y : Y) :
      PreservesFiniteColimits
        (TopCat.Sheaf.forget AddCommGrpCat.{0} Y ⋙ stalkFunctor AddCommGrpCat.{0} y) :=
    inferInstance
  exact h (TopCat.of Z) x

attribute [local instance] additivity colimits

abbrev V (F : AbSheaf Z) := (functor x).obj F

def map : V x F →+ V x G := ((functor x).map a).hom

theorem comp (z : V x F) :
    map x (a ≫ b) z = map x b (map x a z) := by
  unfold map
  rw [Functor.map_comp]
  rfl

theorem id (z : V x F) : map x (𝟙 F) z = z := by
  unfold map
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem zero (z : V x F) : map x (0 : F ⟶ G) z = 0 := by
  unfold map
  rw [Functor.map_zero]
  rfl

theorem add (u : F ⟶ G) (z : V x F) :
    map x (a + u) z = map x a z + map x u z := by
  unfold map
  rw [Functor.map_add]
  rfl

theorem germ_map {U : Opens Z} (h : x ∈ U) (s : ASec F U) :
    map x a (germ F.obj U x h s) = germ G.obj U x h (aa a U s) :=
  stalkFunctor_map_germ_apply U x h a.hom s

theorem ext {a b : F ⟶ G} (h : ∀ x : Z, ∀ z : V x F, map x a z = map x b z) : a = b := by
  ext U s
  apply section_ext G U.unop
  intro x hx
  exact (germ_map x a hx s).symm.trans
    ((h x _).trans (germ_map x b hx s))

theorem mono_iff : Mono a ↔ ∀ x : Z, Function.Injective (map x a) :=
  (mono_iff_stalk_mono a).trans (forall_congr' fun _ => AddCommGrpCat.mono_iff_injective _)

theorem epi_iff : Epi a ↔ ∀ x : Z, Function.Surjective (map x a) := by
  constructor
  · intro e x
    exact (AddCommGrpCat.epi_iff_surjective ((functor x).map a)).mp inferInstance
  · intro t
    refine ⟨fun g h e => ?_⟩
    apply AbPoint.ext
    intro y z
    obtain ⟨z,rfl⟩ := t y z
    rw [← comp,← comp,e]

theorem iso_iff : IsIso a ↔ ∀ x : Z, Function.Bijective (map x a) := by
  constructor
  · intro e x
    exact (ConcreteCategory.isIso_iff_bijective ((functor x).map a)).mp inferInstance
  · intro e
    have := (mono_iff a).mpr (fun y => (e y).1)
    have := (epi_iff a).mpr (fun y => (e y).2)
    exact isIso_of_mono_of_epi a
end Oka.Grauert.AbPoint
