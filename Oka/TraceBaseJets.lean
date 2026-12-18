module

public import Oka.TraceBaseClosed

/-! Transport the quotient of the source stalk to the same quotient of fibre cohomology, without imposing flatness. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase IdealFamily ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W' : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X]
variable [T2Space Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)

def jets (P : Ideals S) (n : ℕ) :
    let _ := TraceGerm.moduleAt u.σ p M q
    let _ := TraceGerm.complex u.σ c p M q
    let _ := Module.compHom (stalk S p) (StalkModule.constants c p)
    let _ := TraceGerm.tower u.σ c p M q
    jet u M q c p (P p) n ≃ₗ[ℂ]
      (target f p M q ⧸ TraceChange.multiples u.σ p q (power D P n p) M) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c (Parameter.image u M q) p
  let _ := TraceGerm.moduleAt u.σ p M q
  let _ := TraceGerm.complex u.σ c p M q
  let _ := Module.compHom (stalk S p) (StalkModule.constants c p)
  let _ := StalkModule.tower c (Parameter.image u M q) p
  let _ := TraceGerm.tower u.σ c p M q
  exact Tower.pieceTransport (P p) (P p) (RingEquiv.refl _) (TraceGerm.complexLinear u.σ c p M q hf)
    (by exact Ideal.map_id _) (TraceGerm.equiv_smul u.σ c p M hf q) n

omit [T2Space Y] in
theorem jets_mk (P : Ideals S) (n : ℕ) (x : Adic.E u q c p M) :
    let _ := TraceGerm.moduleAt u.σ p M q
    jets u q c p hf P n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (SupportTrace.equiv u.σ c p M hf q x) := rfl
end Oka.Grauert.TraceBase
