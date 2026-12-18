module

public import Oka.TraceFrameTransport

/-! One system of coordinates for all ideal restrictions on a stable open set. -/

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

omit [T2Space X] in
include hp s l in
theorem reduces :
    TraceChange.Reduces u.σ p q (P p) (TraceIdeal.out u d P M) :=
  (TraceIdeal.bijective u q p d (TraceIdeal.kills u p d M l)).mp ((s.2 p hp).2 P l)

def onIdeal :
    let _ := StalkRing.ring D p
    (I → stalk S p ⧸ P p) ≃ₗ[stalk S p] TraceTower.H u.σ p (TraceIdeal.cut u d P M) q :=
  let _ := StalkRing.ring D p
  quotient u q c p hf x (FrameDomain.matrix_of_frame u q c p x hp s.1)
    (reduces u q c p d l x hp s)

theorem onIdeal_apply (z : I → stalk S p) :
    let _ := StalkRing.ring D p
    onIdeal u q c p d l hf x hp s (modIdeal (P p) I z) =
      induced u.σ p q (TraceIdeal.out u d P M) (evaluate u q p x z) :=
  quotient_apply u q c p hf x (FrameDomain.matrix_of_frame u q c p x hp s.1) (reduces u q c p d l x hp s) z

theorem onIdeal_unit (i : I) :
    let _ := StalkRing.ring D p
    onIdeal u q c p d l hf x hp s (Pi.single i 1) =
      induced u.σ p q (TraceIdeal.out u d P M) (columns u q p x i) :=
  quotient_unit u q c p hf x (FrameDomain.matrix_of_frame u q c p x hp s.1) (reduces u q c p d l x hp s) i

theorem onIdeal_change (k : Local Q) (e : P ≤ Q) :
    let _ := StalkRing.ring D p
    ∀ z : I → stalk S p ⧸ P p,
      induced u.σ p q (TraceTower.change u d (𝟙 M) k e) (onIdeal u q c p d l hf x hp s z) =
        onIdeal u q c p d k hf x hp s (fun i => Submodule.factor (e p) (z i)) := by
  have eq : TraceIdeal.out u d P M ≫ TraceTower.change u d (𝟙 M) k e = TraceIdeal.out u d Q M :=
    (TraceTower.comm u d (𝟙 M) k e).trans (Category.id_comp _)
  exact transport u q c p hf x (FrameDomain.matrix_of_frame u q c p x hp s.1)
    (reduces u q c p d l x hp s) (reduces u q c p d k x hp s) (e p) _ eq
end Oka.Grauert.TraceFrame
