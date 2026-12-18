module

public import Oka.ClosedClassesProjection

/-! The kernel of the projection is exactly the product ideal on cohomology over a Stein base. -/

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

include a b H hf hM

theorem onBase_multiples (l : List (Coeff S ⊤)) :
    onBase u q (multiples u q M l) =
      ideal l • (⊤ : Submodule (Coeff S ⊤) (Sec (Parameter.image u M q) ⊤)) := by
  let _ := over u q M
  have e : Function.Surjective (edge u q M) := (leray u q a b H hf hM).surjective
  unfold onBase multiples
  rw [Submodule.map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr e]

theorem project_kernel (l : List (Coeff S ⊤)) :
    let _ := over u q M
    LinearMap.ker (project u q M l) = multiples u q M l := by
  let _ := over u q M
  ext x
  rw [← in_onBase u q a b H hf hM (multiples u q M l) x,onBase_multiples u q a b H hf hM,
    ← Restriction.cut_kernel D _ _ H (grauert_on_support u a b hf hM q)]
  rfl
end Oka.Grauert.ClosedChange

