module

public import Oka.ClosedClassesMap

/-! Excision to the actual inverse image of a closed subset, linear over the ring of the base. -/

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

abbrev inclusion (f : TopCat.of X ⟶ TopCat.of Y) (E : Set Y) :
    TopCat.of (f ⁻¹' E) ⟶ TopCat.of X := TopCat.ofHom ⟨Subtype.val,continuous_subtypeVal⟩

theorem closed (f : TopCat.of X ⟶ TopCat.of Y) (e : IsClosed E) :
    Topology.IsClosedEmbedding (inclusion f E) :=
  (e.preimage f.hom.continuous).isClosedEmbedding_subtypeVal

theorem support {N : SheafOfModules.{0} R} (h : moduleSupport N ⊆ f ⁻¹' E) :
    moduleSupport N ⊆ range (inclusion f E) := fun x hx => ⟨⟨x,h hx⟩,rfl⟩

abbrev onPreimage (f : TopCat.of X ⟶ TopCat.of Y) (E : Set Y) (N : SheafOfModules.{0} R)
    (q : ℕ) := ClosedSupport.space (inclusion f E) N q

open scoped ClosedSupport

abbrev baseModule (E : Set Y) (N : SheafOfModules.{0} R) :
    Module (Coeff S ⊤) (onPreimage f E N q) :=
  let _ := ClosedSupport.scalarAction (ClosedSupport.inverseImage (inclusion f E)) N q
  Module.compHom _ (show Coeff S ⊤ →+* Coeff R ⊤ from pull u.σ ⊤)

variable [T2Space X]

def excision (e : IsClosed E) (h : moduleSupport N ⊆ f ⁻¹' E) :
    let _ := over u q N
    let _ := baseModule u q E N
    (under N).H q ≃ₗ[Coeff S ⊤] onPreimage f E N q := by
  let _ := over u q N
  let _ := baseModule u q E N
  have t := ClosedSupport.supported (support h)
  exact { ClosedSupport.cohomology (closed f e) t q with
    map_smul' := fun z x => ClosedSupport.natural (closed f e) t t
      (mult N (pull u.σ ⊤ z)) q x }
end Oka.Grauert.ClosedChange

