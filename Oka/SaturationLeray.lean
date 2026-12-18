module

public import Oka.SaturationCountable
public import Oka.SaturationStein
public import Oka.JetInterpolationLeray
public import Oka.FormalLiftsGlobal

/-! The Leray edge map is linear over the global functions on the base. Submodules of actual cohomology can be sent to section modules without choosing representatives. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Saturation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre FormalLifts
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)

abbrev over (M : SheafOfModules.{0} R) : Module (Coeff S ⊤) ((under M).H q) :=
  let _ := ringModule M q
  Module.compHom _ (show Coeff S ⊤ →+* Coeff R ⊤ from pull u.σ ⊤)

abbrev Classes (M : SheafOfModules.{0} R) :=
  let _ := over u q M
  Submodule (Coeff S ⊤) ((under M).H q)

def edge (M : SheafOfModules.{0} R) :
    let _ := over u q M
    (under M).H q →ₗ[Coeff S ⊤] Sec (Parameter.image u M q) ⊤ := by
  let _ := over u q M
  exact { Leray.edge u.σ M q with map_smul' := Leray.edge_smul u.σ q }

abbrev onBase (P : Classes u q M) :=
  let _ := over u q M
  P.map (edge u q M)

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)

include a b H hf hM

def leray :
    let _ := over u q M
    (under M).H q ≃ₗ[Coeff S ⊤] Sec (Parameter.image u M q) ⊤ :=
  let _ := over u q M
  LinearEquiv.ofBijective (edge u q M) (Leray.bijective q u a b H hf hM)

theorem in_onBase (P : Classes u q M) (x : (under M).H q) :
    edge u q M x ∈ onBase u q P ↔ x ∈ P := by
  let _ := over u q M
  constructor
  · rintro ⟨z,hz,e⟩
    exact (leray u q a b H hf hM).injective e ▸ hz
  exact fun h => ⟨x,h,rfl⟩
end Oka.Grauert.Saturation
