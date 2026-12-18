module

public import Oka.TraceIdealCriterion

/-! The quotient ideal annihilates the entire target, including classes that do not lift from M. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceIdeal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily CompactTrace TraceScalar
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

theorem kills_id [Epi v] (h : KillsOver u p d P v) : KillsOver u p d P (𝟙 N) := by
  intro x y hy
  obtain ⟨z,hz,rfl⟩ := part_onto d v x.val y hy
  rw [h x z hz,map_zero]

theorem target_smul [Epi v] (h : KillsOver u p d P v)
    {z : StalkRing.stalk S p} (hz : z ∈ P p) (x : target f p N q) :
    let _ := TraceGerm.moduleAt u.σ p N q
    z • x = 0 := by
  let _ := TraceGerm.moduleAt u.σ p N q
  exact (right_id p N (f := f) q (z • x)).symm.trans
    (annihilates u q p d (kills_id u p d h) hz x)

theorem annihilator [Epi v] (h : KillsOver u p d P v) :
    let _ := StalkRing.ring D p
    let _ := TraceGerm.moduleAt u.σ p N q
    P p ≤ Module.annihilator (StalkRing.stalk S p) (target f p N q) := by
  let _ := StalkRing.ring D p
  let _ := TraceGerm.moduleAt u.σ p N q
  intro _ _ z hz
  exact Module.mem_annihilator.mpr (target_smul u q p d h hz)
end Oka.Grauert.TraceIdeal
