module

public import Oka.GenericCohomologyTransport

/-! Independence from the choice of square and restriction to locally closed subspaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Generic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 188000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing StalkModule RegularSequence RelativeFlatness ComplexStalk BaseChange
open scoped ENat
variable {W X Y Z : AnalyticSpace} {f : X ⟶ Y} {M N : SheafOfModules.{0} X.R}
variable {j : W ⟶ X} {g : W ⟶ Z} {i : Z ⟶ Y} {y : Y} {q n r : ℕ}
variable {E F : Set Y} {U : Opens Y}
variable {T D : AnalyticSpace} {z : Z} {d : T ⟶ W} {a : T ⟶ X} {b : T ⟶ Z}
attribute [local instance] StalkModule.structureAt

def OnBase (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (i : Z ⟶ Y) (z : Z) :=
  z ∉ exceptional (pullback.snd f i) ((pull (pullback.fst f i)).obj M)

theorem along_composite (s : IsPullback j g f i)
    (h : ProperSupport f.base M) (m : Coherent X.R M) {b : T ⟶ D} {k : D ⟶ Z}
    (w : IsPullback d b g k) (t : ∀ p, k.base p ∉ exceptional g ((pull j).obj M))
    {a : T ⟶ X} (u : d ≫ j = a) (p : D) :
    p ∉ exceptional b ((pull a).obj M) := by
  subst a
  exact of_iso (pullCompose j d M).symm
    (stable (proper_module s h) (coherent_pull _ m) w t p)

theorem reselect (s : IsPullback j g f i)
    (h : ProperSupport f.base M) (m : Coherent X.R M)
    (t : ∀ z, z ∉ exceptional g ((pull j).obj M))
    (w : IsPullback a b f i) (z : Z) : z ∉ exceptional b ((pull a).obj M) := by
  let d := s.lift a b w.w
  have v : d ≫ j = a := s.lift_fst _ _ _
  have e : d ≫ g = b ≫ 𝟙 Z := (s.lift_snd _ _ _).trans (Category.comp_id _).symm
  have l : IsPullback d b g (𝟙 Z) :=
    IsPullback.of_right (by rw [v,Category.id_comp]; exact w) e s
  exact along_composite s h m l (fun z => t z) v z

theorem OnBase.square (h : ProperSupport f.base M) (m : Coherent X.R M)
    (t : ∀ z, OnBase f M i z) (s : IsPullback j g f i) (z : Z) :
    z ∉ exceptional g ((pull j).obj M) :=
  reselect (FibreProduct.canonical f i) h m t s z

theorem OnBase.restrict (h : ProperSupport f.base M) (m : Coherent X.R M)
    (k : D ⟶ Z) (t : ∀ p, OnBase f M i (k.base p)) (p : D) : OnBase f M (k ≫ i) p := by
  let s := FibreProduct.canonical f i
  let w := FibreProduct.canonical (pullback.snd f i) k
  exact reselect (w.paste_horiz s) h m (along_composite s h m w t rfl)
    (FibreProduct.canonical f (k ≫ i)) p
end Oka.Grauert.AnalyticSpace.Cohomology.Generic
