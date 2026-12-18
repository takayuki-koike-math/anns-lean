module

public import Oka.IdealClassesSections

/-! The saturation of the multiples of cohomology classes, transported by the Leray edge map. For a finitely generated ideal it is just the ordinary product. -/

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

abbrev kernelClasses (M : SheafOfModules.{0} R) (K : Ideal (Coeff S ⊤)) : Classes u q M :=
  let _ := over u q M
  (relations (Parameter.image u M q) K).comap (edge u q M)

abbrev productClasses (M : SheafOfModules.{0} R) (K : Ideal (Coeff S ⊤)) : Classes u q M :=
  let _ := over u q M
  K • (⊤ : Classes u q M)

variable (K : Ideal (Coeff S ⊤))
include a b H hf hM

theorem onBase_product : onBase u q (productClasses u q M K) =
    K • (⊤ : Submodule (Coeff S ⊤) (Sec (Parameter.image u M q) ⊤)) := by
  let _ := over u q M
  have e : Function.Surjective (edge u q M) := (leray u q a b H hf hM).surjective
  unfold onBase productClasses
  rw [Submodule.map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr e]

theorem onBase_kernel : onBase u q (kernelClasses u q M K) =
    Saturation.saturate (onBase u q (productClasses u q M K)) := by
  let _ := over u q M
  rw [onBase_product u q a b H hf hM]
  exact Submodule.map_comap_eq_of_surjective
    (show Function.Surjective (edge u q M) from (leray u q a b H hf hM).surjective) _

end Oka.Grauert.IdealFamily

