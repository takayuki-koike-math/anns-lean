module

public import Oka.ClosedSupportLinear
public import Oka.FibreSupportClasses

/-! Ordinary cohomology on the actual fibre with the pullback of the underlying abelian sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.OnFibre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cartan Serre
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M : SheafOfModules.{0} R}


def inclusion (f : TopCat.of X ⟶ TopCat.of Y) (p : Y) :
    TopCat.of (Fiber f p) ⟶ TopCat.of X := TopCat.ofHom ⟨Subtype.val,continuous_subtypeVal⟩

theorem closed [T1Space Y] (f : TopCat.of X ⟶ TopCat.of Y) (p : Y) :
    Topology.IsClosedEmbedding (inclusion f p) :=
  (show IsClosed ({p} : Set Y) from isClosed_singleton).preimage f.hom.continuous |>.isClosedEmbedding_subtypeVal

theorem supported (h : OverPoint f p M) : moduleSupport M ⊆ range (inclusion f p) :=
  fun x hx => ⟨⟨x,h x hx⟩,rfl⟩

abbrev restrict (f : TopCat.of X ⟶ TopCat.of Y) (p : Y) (M : SheafOfModules.{0} R) :
    AbSheaf (Fiber f p) :=
  (TopCat.Sheaf.pullback AddCommGrpCat.{0} (inclusion f p)).obj (under M)

abbrev scalarModule (f : TopCat.of X ⟶ TopCat.of Y) (p : Y)
    (c : ℂ →+* Coeff R ⊤) (M : SheafOfModules.{0} R) (q : ℕ) :
    Module ℂ ((restrict f p M).H q) :=
  ClosedSupport.complex (inclusion f p) c M q

abbrev dimension (f : TopCat.of X ⟶ TopCat.of Y) (p : Y)
    (c : ℂ →+* Coeff R ⊤) (M : SheafOfModules.{0} R) (q : ℕ) :=
  let _ := scalarModule f p c M q
  Module.finrank ℂ ((restrict f p M).H q)

variable [T2Space X] [T1Space Y]

def excision (h : OverPoint f p M) (c : ℂ →+* Coeff R ⊤) (q : ℕ) :
    let _ := complexModule c M q
    let _ := scalarModule f p c M q
    (under M).H q ≃ₗ[ℂ] (restrict f p M).H q :=
  ClosedSupport.linear (closed f p) c (supported h) q

end Oka.Grauert.OnFibre
