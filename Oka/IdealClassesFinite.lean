module

public import Oka.IdealClassesRelations

/-! Finite generation removes the saturation. A germ criterion works in complete generality. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections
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
variable (hr : Coherent S (SheafOfModules.unit S))
variable {P Q : Ideals S} {v : M ⟶ N}
variable {K : Ideal (Coeff S ⊤)}

variable (K : Ideal (Coeff S ⊤))

include a b H hf hM c in
theorem kernelClasses_fg (k : K.FG) :
    kernelClasses u q M K = productClasses u q M K := by
  let _ := over u q M
  refine Submodule.ext fun x => ?_
  change edge u q M x ∈ relations (Parameter.image u M q) K ↔ _
  rw [relations_eq D c H (grauert_on_support u a b hf hM q) k,
    ← onBase_product u q a b H hf hM K,in_onBase u q a b H hf hM]

include a b H hf hM c in
theorem kernelClasses_mem (x : (under M).H q) :
    x ∈ kernelClasses u q M K ↔ ∀ y, JetInterpolation.atPoint c
      (Parameter.image u M q) y (edge u q M x) ∈ part c (AnalyticSets.ext K)
        (Parameter.image u M q) y := by
  let _ := over u q M
  have t := grauert_on_support u a b hf hM q
  change edge u q M x ∈ Saturation.saturate
    (K • (⊤ : Submodule (Coeff S ⊤) (Sec (Parameter.image u M q) ⊤))) ↔ _
  rw [Saturation.mem D c _ b t]
  refine forall_congr' fun y => ?_
  exact iff_of_eq (congrArg (fun W : JetInterpolation.Part c (Parameter.image u M q) y =>
    JetInterpolation.atPoint c (Parameter.image u M q) y (edge u q M x) ∈ W)
    (Restriction.product_top D c _ y H t K))
end Oka.Grauert.IdealFamily
