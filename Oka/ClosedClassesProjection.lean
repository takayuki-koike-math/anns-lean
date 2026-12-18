module

public import Oka.ClosedClassesSquare

/-! Global sections of the quotient of the higher direct image and the natural comparison square. -/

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

def project (M : SheafOfModules.{0} R) (l : List (Coeff S ⊤)) :
    let _ := over u q M
    (under M).H q →ₗ[Coeff S ⊤] Sec (Adic.cut D (Parameter.image u M q) l) ⊤ :=
  let _ := over u q M
  (action (Adic.π D (Parameter.image u M q) l) ⊤).comp (edge u q M)

abbrev multiples (M : SheafOfModules.{0} R) (l : List (Coeff S ⊤)) : Classes u q M :=
  let _ := over u q M
  ideal l • (⊤ : Classes u q M)

theorem commutes (x : (under M).H q) :
    edge u q (Q u M l) (mapH u q (out u M l) x) =
      action (comparison u q M l) ⊤ (project u q M l x) := by
  rw [edge_map,project,LinearMap.comp_apply,action_comp,factor]

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (H : IsStein B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars)
variable (flat : ∀ x, FlatOver u M d x)
variable (hr : Coherent S (SheafOfModules.unit S))
include a b H hf hM

theorem project_onto (l : List (Coeff S ⊤)) :
    Function.Surjective (project u q M l) := by
  let _ := over u q M
  have e := grauert_on_support u a b hf hM q
  exact ((Generation.epi_iff (Adic.π D (Parameter.image u M q) l) D H e
    (Adic.coherent D _ e _)).mp (by infer_instance)).comp
      (show Function.Surjective (edge u q M) from (leray u q a b H hf hM).surjective)
end Oka.Grauert.ClosedChange

