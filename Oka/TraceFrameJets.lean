module

public import Oka.TraceFrameStable

/-! Coordinates of genuine infinitesimal fibre cohomology, with the exact transition formula. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceFrame
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily LocalRank RegularSequence Stein.Thickening TraceChange TraceTower StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (d : ℂ →+* Coeff R ⊤) {P Q : Ideals S} (l : Local P)
variable {I : Type} [Fintype I] [T2Space X] (hf : ProperSupport f M)
variable (x : I → (under M).H q)
variable (h : Function.Bijective (FrameDomain.matrix u q c p x))
variable {J : Ideal (stalk S p)} {v : M ⟶ N}
variable (t : TraceChange.Reduces u.σ p q J v)
variable (hp : p ∈ V) (s : GlobalFrame.Stable u q c d x V)

def atLevel (n : ℕ) :
    let _ := StalkRing.ring D p
    (I → stalk S p ⧸ P p ^ n) ≃ₗ[stalk S p] level u q p d P M n :=
  let _ := StalkRing.ring D p
  onIdeal u q c p d (l.pow D n) hf x hp s

theorem atLevel_apply (n : ℕ) (z : I → stalk S p) :
    let _ := StalkRing.ring D p
    atLevel u q c p d l hf x hp s n (modIdeal (P p ^ n) I z) =
      send u q p d P M n (evaluate u q p x z) :=
  onIdeal_apply u q c p d (l.pow D n) hf x hp s z

theorem atLevel_unit (n : ℕ) (i : I) :
    let _ := StalkRing.ring D p
    atLevel u q c p d l hf x hp s n (Pi.single i 1) =
      TraceInterpolation.jet u q p d P M n (x i) :=
  onIdeal_unit u q c p d (l.pow D n) hf x hp s i

theorem atLevel_sum (n : ℕ) (z : I → stalk S p) :
    let _ := StalkRing.ring D p
    atLevel u q c p d l hf x hp s n (modIdeal (P p ^ n) I z) =
      ∑ i, z i • TraceInterpolation.jet u q p d P M n (x i) :=
  quotient_sum u q c p hf x (FrameDomain.matrix_of_frame u q c p x hp s.1)
    (reduces u q c p d (l.pow D n) x hp s) z

theorem atLevel_down {n m : ℕ} (e : n ≤ m) :
    let _ := StalkRing.ring D p
    ∀ z : I → stalk S p ⧸ P p ^ m,
      down u q p d M l e (atLevel u q c p d l hf x hp s m z) =
        atLevel u q c p d l hf x hp s n
          (fun i => Submodule.factor (power_le D P e p : P p ^ m ≤ P p ^ n) (z i)) :=
  onIdeal_change u q c p d (l.pow D m) hf x hp s (l.pow D n) (power_le D P e)
end Oka.Grauert.TraceFrame
