module

public import Oka.OpenLift
public import Oka.ClosedFibre

/-! The actual topological fibre as a closed subspace of the inverse image of any open neighbourhood. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Locality
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
open Cartan Serre Stein.Open
variable (f) (U) (x : U)


def fibreHomeo : Fiber f x.val ≃ₜ Fiber (part f U) x where
  toFun z := ⟨⟨z.val,show f z.val ∈ U from z.property.symm ▸ x.property⟩,Subtype.ext z.property⟩
  invFun z := ⟨z.val.val,congrArg Subtype.val z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

def fibreInc : TopCat.of (Fiber f x.val) ⟶ TopCat.of (pre f U) :=
  TopCat.ofHom ⟨fun z => (fibreHomeo f U x z).val,
    continuous_subtypeVal.comp (fibreHomeo f U x).continuous⟩

theorem fibreInc_val (z : Fiber f x.val) : (fibreInc f U x z).val = z.val := rfl

theorem fibreInc_closed [T1Space Y] : Topology.IsClosedEmbedding (fibreInc f U x) :=
  (OnFibre.closed (part f U) x).comp (fibreHomeo f U x).isClosedEmbedding

theorem fibreInc_range {L : SheafOfModules.{0} (Open.ring (pre f U) R)}
    (h : OverPoint (part f U) x L) : moduleSupport L ⊆ range (fibreInc f U x) := by
  intro z hz
  exact ⟨(fibreHomeo f U x).symm ⟨z,h z hz⟩,rfl⟩

end Oka.Grauert.Locality
