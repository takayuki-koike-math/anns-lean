module

public import Oka.TraceInterpolationJets

/-! Stalk classes differing by powers of a primary ideal give congruent ordinary fibre restrictions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceInterpolation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower TraceRestriction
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

variable [T2Space X] (hf : ProperSupport f M)

theorem modulus {n : ℕ} {x : source u.σ c p M q}
    (h : FormalLifts.InPower c p (P p) (im u.σ M q) n x) :
    SupportTrace.equiv u.σ c p M hf q x ∈ multiples u q p M P n := by
  let _ := StalkRing.ring D p
  let _ := StalkModule.structureAt c (im u.σ M q) p
  let v := TraceFormal.linear u q c p hf
  change v x ∈ multiples u q p M P n
  unfold FormalLifts.InPower at h
  refine Submodule.smul_induction_on (p := fun z => v z ∈ multiples u q p M P n) h ?_ ?_
  · intro z hz y _
    rw [map_smul]
    exact Submodule.smul_mem_smul hz Submodule.mem_top
  · intro y z hy hz
    rw [map_add]
    exact Submodule.add_mem _ hy hz

theorem modulus_sub {n : ℕ} {s : Sec (im u.σ M q) ⊤} {v : H u.σ p M q}
    (h : FormalLifts.InPower c p (P p) (im u.σ M q) n
      (JetInterpolation.atPoint c _ p s - (SupportTrace.equiv u.σ c p M hf q).symm v))
    {x : (under M).H q} (hx : LerayBoundary.edge u.σ M q x = s) :
    (show H u.σ p M q from value f q p M x) - v ∈ multiples u q p M P n := by
  have t := modulus u q c p hf (P := P) h
  rw [map_sub,AddEquiv.apply_symm_apply,← hx] at t
  unfold JetInterpolation.atPoint at t
  rw [← TraceRestriction.atPoint_apply u.σ c p M q x,TraceRestriction.comparison u.σ c p M hf] at t
  exact t
end Oka.Grauert.TraceInterpolation
