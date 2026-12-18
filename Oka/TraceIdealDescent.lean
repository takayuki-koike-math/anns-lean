module

public import Oka.TraceIdealScalar

/-! The coefficient map on fibre cohomology factors through reduction by the base ideal. -/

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

theorem annihilates (h : KillsOver u p d P v) {z : StalkRing.stalk S p}
    (hz : z ∈ P p) (x : target f p M q) :
    let _ := TraceGerm.moduleAt u.σ p M q
    rightMap f p v q (z • x) = 0 := by
  change Sheaf.H.map (traceMap f p v) q (Sheaf.H.map (TraceGerm.scalar u.σ p M z) q x) = 0
  rw [← Sheaf.H.map_comp_apply,scalar u p d h hz]
  have e := Sheaf.H.map_add_apply (0 : trace f p M ⟶ trace f p N) 0 x
  rw [zero_add] at e
  exact add_eq_left.mp e.symm

theorem subset (h : KillsOver u p d P v) :
    let _ := TraceGerm.moduleAt u.σ p M q
    let _ := TraceGerm.moduleAt u.σ p N q
    TraceChange.multiples u.σ p q (P p) M ≤ LinearMap.ker (TraceGerm.map u.σ p q v) := by
  let _ := TraceGerm.moduleAt u.σ p M q
  let _ := TraceGerm.moduleAt u.σ p N q
  intro _ _ x hx
  change x ∈ P p • (⊤ : Submodule (StalkRing.stalk S p) (target f p M q)) at hx
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro z hz y _
    exact LinearMap.mem_ker.mpr (annihilates u q p d h hz y)
  · intro a b ha hb
    exact Submodule.add_mem _ ha hb

def comparison (h : KillsOver u p d P v) :
    let _ := TraceGerm.moduleAt u.σ p M q
    let _ := TraceGerm.moduleAt u.σ p N q
    (target f p M q ⧸ TraceChange.multiples u.σ p q (P p) M) →ₗ[StalkRing.stalk S p]
      target f p N q := by
  let _ := TraceGerm.moduleAt u.σ p M q
  let _ := TraceGerm.moduleAt u.σ p N q
  exact Submodule.liftQ _ (TraceGerm.map u.σ p q v) (subset u q p d h)

theorem apply_mk (h : KillsOver u p d P v) (x : target f p M q) :
    let _ := TraceGerm.moduleAt u.σ p M q
    let _ := TraceGerm.moduleAt u.σ p N q
    comparison u q p d h (Submodule.Quotient.mk x) = rightMap f p v q x := rfl
end Oka.Grauert.TraceIdeal
