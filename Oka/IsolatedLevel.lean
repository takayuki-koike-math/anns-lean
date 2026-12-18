module

public import Oka.IsolatedLocal

/-! Intrinsic cohomology of an infinitesimal fibre specified by one ideal in the local ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Isolated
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

variable {J : Ideal (stalk S p)} (W V' Z : Equations S p J) (hw : W.closedAt D) (hv : V'.closedAt D) (hz : Z.closedAt D)

abbrev H (M : SheafOfModules.{0} R) (J : Ideal (stalk S p)) (n : ℕ) :=
  TraceBase.fibre u q c p (TraceTower.piece u d (family p J) M n)

def level (n : ℕ) :
    ↥(cohomology u M q c p W n) ≃ₗ[ℂ] ↥(H u q c p d M J n) :=
  TraceBase.identify u q c p d a b hf (local_of_closed b W hw)
    (here p J) W hw (subset p J) n

theorem level_change (n : ℕ) (x : jet u M q c p J n) :
    let _ := TraceGerm.moduleAt u.σ p M q
    let _ := TraceGerm.moduleAt u.σ p (TraceTower.piece u d (family p J) M n) q
    level u q c p d a b hf W hw n (LocalAdic.change u M q c p W a hw n x) =
      TraceIdeal.reduce u q p d M ((local_of_closed b W hw).pow D n)
        (TraceBase.sourceEquiv u q c p hf (here p J) n rfl x) :=
  TraceBase.square u q c p d a b hf (local_of_closed b W hw)
    (here p J) W hw (subset p J) n x

theorem level_down (i n : ℕ) (x : ↥(cohomology u M q c p W (i+n))) :
    level u q c p d a b hf W hw n (LocalAdic.transition u M q c p W i n x) =
      rightMap f p (TraceTower.transition u d M (local_of_closed b W hw)
        (Nat.le_add_left n i)) q (level u q c p d a b hf W hw (i+n) x) :=
  TraceBase.identify_down u q c p d a b hf (local_of_closed b W hw)
    (here p J) W hw (subset p J) i n x
end Oka.Grauert.Isolated
