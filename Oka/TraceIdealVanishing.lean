module

public import Oka.TraceChangeLocus

/-! A section vanishes on the inverse image exactly when its ambient germs vanish at every point of the subset. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceIdeal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily CompactTrace TraceScalar
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {U V D : Opens X} {Z : Set X} {M N : SheafOfModules.{0} R}
variable (d : ℂ →+* Coeff R ⊤)

theorem vanishes (s : Sec M U) :
    onSec Z (under M) U s = 0 ↔ ∀ z : Z, ∀ h : z.val ∈ U, germ d M h s = 0 := by
  constructor
  · intro t z hz
    obtain ⟨W,hw,i,e⟩ := CompactTrace.local_zero (Z := Z) (F := under M) (U := U) s t z hz
    have a : rst M i s = 0 := e
    exact (ComplexStalk.at_res d i hw s).symm.trans (by rw [a,at_zero])
  intro t
  choose W hw i e using fun z : tr Z U => ComplexStalk.vanishes (t z.val z.property)
  refine rr_eq (CompactTrace.inv Z (under M)) (fun z => tr Z (W z)) (fun z => tr_mono Z (i z))
    (fun z hz => ⟨⟨z,hz⟩,hw ⟨z,hz⟩⟩) _ _ ?_
  intro z
  have a : rr (under M) (i z) s = 0 := e z
  rw [← onSec_res Z (under M) (i z) s,a,map_zero,map_zero]
end Oka.Grauert.TraceIdeal
