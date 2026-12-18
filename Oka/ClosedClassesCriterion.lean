module

public import Oka.ClosedClassesKernel

/-! For a Stein base the sheaf comparison is equivalent to lifting of cohomology classes with the prescribed kernel. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {l m : List (Coeff S ⊤)} {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (H : IsStein B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars)
variable (flat : ∀ x, FlatOver u M d x)
variable (hr : Coherent S (SheafOfModules.unit S))
variable (l : List (Coeff S ⊤))
include a b H hf hM

theorem sections_iff :
    let _ := over u q M
    let _ := over u q (Q u M l)
    IsIso (comparison u q M l) ↔
      Function.Surjective (mapH u q (out u M l)) ∧
      LinearMap.ker (mapH u q (out u M l)) = multiples u q M l := by
  let _ := over u q M
  let _ := over u q (Q u M l)
  have hQ : Coherent R (Q u M l) := Adic.coherent T M hM _
  have hF : ProperSupport f (Q u M l) := hf.mono (Adic.support T M _)
  have hc := Adic.coherent D _ (grauert_on_support u a b hf hM q) l
  have ht := grauert_on_support u a b hF hQ q
  dsimp only
  rw [Generation.iso_iff _ D H hc ht,← project_kernel u q a b H hf hM l]
  exact square_iff (mapH u q (out u M l)) (edge u q (Q u M l)) (project u q M l)
    (action (comparison u q M l) ⊤) (Leray.bijective q u a b H hF hQ)
    (project_onto u q a b H hf hM l) (commutes u q)
end Oka.Grauert.ClosedChange
