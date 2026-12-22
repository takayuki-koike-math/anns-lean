module

public import ANNSUedaBridge.FrameValues
public import ANNSUedaBridge.JetClassesSuspension

/-! # IV.7.2 and IV.8.7. First-return order detects a nonzero H¹ class. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200



open SmoothCurve Ueda.Formal
namespace Data
variable (S : Data) {n q : ℕ}

/-- A germ computation detects a unique nonzero fixed-frame obstruction class. -/
theorem return_obstruction (hq : 0 < q) (hm : S.μ^q = 1) (n : ℕ) :
    S.returnOrder q = ↑(n+1+1) ↔
      ∃ u, u ≠ 0 ∧ (S.scaled.ueda S.thin).obstructions S.scaled.covers n = {u} :=
  (S.exact_iff_return hq hm (n+1)).symm.trans
    (System.type_iff_singleton S.compact S.thin S.smooth S.scaled_order n)

theorem gamma_lifts (hg : S.scaled.Gamma S.thin) :
    (S.scaled.ueda S.thin).EveryFrameLifts S.center ∧
    (∀ n,Surjective (project (E := ℂ × ℂ) S.center ⊤ n) ∧
      Surjective (Line.GlobalJet.completionUnits S.center n)) ∧
    ¬ (S.scaled.ueda S.thin).TrivialNear S.center :=
  ⟨System.every_of_formal (S.smooth.reduced S.compact.isClosed) S.compact S.thin hg.1,
    System.formal_onto (S.smooth.reduced S.compact.isClosed) S.compact S.thin hg.1,hg.2⟩

end Data
end
end ANNS.ChapterIV.Suspension
