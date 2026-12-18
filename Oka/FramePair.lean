module

public import Oka.FrameTail

/-! The two adjacent matrices for a chosen cohomological degree, on a single neighbourhood. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T O : Opens Y} {p : Y} {I J L K : Type}
variable {C : Tower R} {n m : ℕ} {P : Columns (C.X n) U J}

def PairAt (C : Tower R) (O : Opens Y) (n : ℕ) (p : Y) : Prop :=
  ∃ (U V : Opens Y) (i : V ≤ U) (J : Type) (P : Columns (C.X (n+1)) U J)
    (Q : Columns (C.X n) V P.I), p ∈ V ∧
    LocalFrame (C.before n) (C.d n) P i Q ∧ LocalTail C O (n+1) P

theorem HasModels.pair (hc : HasModels C O) (hr : Coherent R (SheafOfModules.unit R))
    (hb : Bounded C m) (hp : p ∈ O) (n : ℕ) : PairAt C O n p := by
  obtain ⟨U,J,P,hu,h⟩ := hc.descend hr hb hp (n+1)
  obtain ⟨V,i,Q,hv,e⟩ := hc.frame hr h hu
  exact ⟨U,V,i,J,P,Q,hv,e,h⟩
end Oka.Grauert.Perfect
