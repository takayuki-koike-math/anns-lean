module

public import Oka.TraceTowerFunctor
public import Oka.FormalComparisonAlgebra

/-! Change of the ideal of completion, including a map of coefficients. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceIdeal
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
variable {P Q : Ideals S} {I : Type} {U : Opens Y}
variable (d : ℂ →+* Coeff R ⊤) {v : M ⟶ N}
variable {K : Ideal (Coeff S ⊤)}
variable {Z : Ideals S} {F : SheafOfModules.{0} R} {i j n m : ℕ}

variable (v : M ⟶ N) (e : P ≤ Q)

include e in
theorem into_multiples (n : ℕ) :
    multiples u q p M P n ≤ (multiples u q p N Q n).comap (induced u.σ p q v) := by
  intro x hx
  change x ∈ power D P n p • (⊤ : Submodule (StalkRing.stalk S p) (H u.σ p M q)) at hx
  rw [Submodule.mem_comap]
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro z hz y _
    rw [map_smul]
    exact Submodule.smul_mem_smul (monotone (D := D) e n p hz) Submodule.mem_top
  · intro y z hy hz
    rw [map_add]
    exact Submodule.add_mem _ hy hz

def transport (e : P ≤ Q) (n : ℕ) :
    residue u q p M P n →ₗ[StalkRing.stalk S p] residue u q p N Q n :=
  Submodule.mapQ _ _ (induced u.σ p q v) (into_multiples u q p v e n)

theorem transport_mk (n : ℕ) (x : H u.σ p M q) :
    transport u q p v e n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (induced u.σ p q v x) := rfl

theorem transport_down (r : n ≤ m) (x : residue u q p M P m) :
    let _ := StalkRing.ring D p
    AdicCompletion.transitionMap (Q p) (H u.σ p N q) r (transport u q p v e m x) =
      transport u q p v e n (AdicCompletion.transitionMap (P p) (H u.σ p M q) r x) := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

theorem natural (l : Local P) (k : Local Q) (n : ℕ) (x : residue u q p M P n) :
    mapLevel u q p d v k e n (compare u q p d M l n x) =
      compare u q p d N k n (transport u q p v e n x) := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact map_send u q p d v k e n x
end Oka.Grauert.TraceTower
