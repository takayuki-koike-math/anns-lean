module

public import Oka.ProperLayers
public import Oka.PolydiscCriterion

/-! The statement for arbitrary locally nilpotent thickenings is equivalent to the reduced-source, smooth polydisc-target statement. The relative analytic estimates are still needed to prove that statement. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} {I : Type} {Ω Λ Δ : I → Opens X}
variable {U V W : Opens X} {l : List I} {a : I} {n : ℕ}
variable {Y : Type} [TopologicalSpace Y]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {P Q : Opens Y}
open Stein Stein.Thickening
variable {A : Functions X} {B : Functions Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}


def unthick (A : Functions X) : Thickening A.R A where
  π := 𝟙 _
  comm x y := A.ext (fun p => by rw [map_mul,map_mul,mul_comm])
  onto a p hp := ⟨_,le_rfl,hp,a,(ρ_id a).symm⟩
  finite := by
    intro p
    refine ⟨⊤,trivial,Empty,inferInstance,Empty.elim,(fun j => j.elim),?_⟩
    intro W i x hx y hy
    change x = 0 at hx
    exact ⟨W,le_rfl,hy,0,by simp [hx]⟩
  nil := by
    intro p
    refine ⟨⊤,trivial,1,?_⟩
    intro W i x hx
    change x = 0 at hx
    change ρ A.R i 1 * x = 0
    rw [hx,mul_zero]

def liftReduced (g : Map A B f) : Layers.Lift (unthick A) (unthick B) g where
  σ := g.ringMap
  square _ _ := rfl

/-- Proper mapping statement with nilpotents on both the domain and the base.
Analytic atlases are required only on the reductions. -/
def GeneralCase : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    {A : Functions X} {B : Functions Y} {f : TopCat.of X ⟶ TopCat.of Y}
    {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
    {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
    (u : Layers.Lift T D g), Atlas A → Atlas B → IsProperMap f →
    ∀ {M : SheafOfModules.{0} R}, Coherent R M →
      ∀ q : ℕ, Coherent S (((direct u.σ).rightDerived q).obj M)

theorem general_iff_reduced : GeneralCase ↔ ReducedCase := by
  constructor
  · intro h X Y _ _ _ _ _ _ _ _ A B f g a b hf M hM q
    exact h (liftReduced g) a b hf hM q
  · intro h X Y _ _ _ _ _ _ _ _ A B f R S T D g u a b hf M hM q
    exact Layers.of_graded u b hM a hf (fun k j =>
      h g a b hf (T.graded_coherent (T.layer_coherent hM k)) j) q

theorem general_iff_polydisc : GeneralCase ↔ Poly.DiscCase :=
  general_iff_reduced.trans reduced_iff_polydisc

theorem general_of_normal (h : Poly.Normal) : GeneralCase :=
  general_iff_reduced.mpr (reduced_of_normal h)

end Oka.Grauert
