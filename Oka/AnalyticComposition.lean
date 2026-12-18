module

public import Oka.RegularHom

/-! Composition of morphisms of thickenings, with the action on sections and on the actual stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Layers
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {L : TopCat.Sheaf RingCat.{0} (TopCat.of Z)}
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {T : Thickening R A} {D : Thickening S B} {H : Thickening L C}
variable {f : TopCat.of X ⟶ TopCat.of Y} {j : TopCat.of Y ⟶ TopCat.of Z}
variable {g : Grauert.Map A B f} {i : Grauert.Map B C j}
variable (u : Layers.Lift T D g) (v : Layers.Lift D H i)

def Lift.comp : Lift T H (g.comp i) where
  σ := { hom := {
    app U := RingCat.ofHom ((pull u.σ (pre j U.unop)).comp (pull v.σ U.unop))
    naturality := by
      intro U V l
      ext s
      change pull u.σ _ (pull v.σ _ (ρ L l.unop.le s)) =
        ρ R (pre_le f (pre_le j l.unop.le)) (pull u.σ _ (pull v.σ _ s))
      rw [pull_res u.σ (pre_le j l.unop.le),pull_res v.σ l.unop.le] } }
  square U s := by
    change T.map (pre f (pre j U)) (pull u.σ (pre j U) (pull v.σ U s)) =
      pull g.ringMap (pre j U) (pull i.ringMap U (H.map U s))
    rw [u.square,v.square]

theorem Lift.comp_pull (U : Opens Z) (s : Coeff L U) :
    pull (u.comp v).σ U s = pull u.σ (pre j U) (pull v.σ U s) := rfl

theorem Lift.comp_stalk (x : X) (s : stalk L (j (f x))) :
    pullAt (u.comp v) x s = pullAt u x (pullAt v (f x) s) := by
  obtain ⟨U,_,h,t,rfl⟩ := StalkRing.repr s (show j (f x) ∈ (⊤ : Opens Z) from trivial)
  rw [pullAt_germ v (f x) h,pullAt_germ u x (show f x ∈ pre j U from h)]
  exact pullAt_germ (u.comp v) x (show (f ≫ j) x ∈ U from h) t

theorem Lift.comp_hom (x : X) :
    pullAt (u.comp v) x = (pullAt u x).comp (pullAt v (f x)) := by
  ext s
  exact u.comp_stalk v x s
end Oka.Grauert.Layers
