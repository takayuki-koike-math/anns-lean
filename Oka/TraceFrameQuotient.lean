module

public import Oka.TraceFrameGerms

/-! An ideal gives exactly the relations between the images of the chosen classes. -/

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

include hf h in
theorem quotient_iff :
    let _ := StalkRing.ring D p
    TraceChange.Reduces u.σ p q J v ↔
      ∃ g : (I → stalk S p ⧸ J) ≃ₗ[stalk S p] TraceTower.H u.σ p N q,
        ∀ z, g (modIdeal J I z) = induced u.σ p q v (evaluate u q p x z) := by
  let _ := StalkRing.ring D p
  exact coordinates_iff J (basis u q c p hf x h) (induced u.σ p q v)

def quotient :
    let _ := StalkRing.ring D p
    (I → stalk S p ⧸ J) ≃ₗ[stalk S p] TraceTower.H u.σ p N q := by
  let _ := StalkRing.ring D p
  exact ((quotient_iff u q c p hf x h).mp t).choose

theorem quotient_apply (z : I → stalk S p) :
    let _ := StalkRing.ring D p
    quotient u q c p hf x h t (modIdeal J I z) =
      induced u.σ p q v (evaluate u q p x z) := by
  let _ := StalkRing.ring D p
  exact ((quotient_iff u q c p hf x h).mp t).choose_spec z

include hf h t in
theorem relations (z : I → stalk S p) :
    induced u.σ p q v (evaluate u q p x z) = 0 ↔ ∀ i, z i ∈ J := by
  let _ := StalkRing.ring D p
  rw [← quotient_apply u q c p hf x h t,map_eq_zero_iff _ (quotient u q c p hf x h t).injective]
  exact ⟨fun e i => Ideal.Quotient.eq_zero_iff_mem.mp (congrFun e i),
    fun e => funext fun i => Ideal.Quotient.eq_zero_iff_mem.mpr (e i)⟩
end Oka.Grauert.TraceFrame
