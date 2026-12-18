module

public import Oka.ForsterTheorem

/-! Arbitrary homogeneous submodule conditions on all germs cut out a closed subspace of the complete parameter space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

abbrev Conditions (M : SheafOfModules.{0} X.R) :=
  ∀ x : X, let _ := StalkModule.structureAt X.scalars M x
           Submodule (X.LocalRing x) (G X.scalars M x)

theorem Frame.limit_mem (F : Forster.Frame M n) (h : x ∈ F.U)
    {a : ℕ → F.Row} {b : F.Row} (ha : Tendsto a atTop (𝓝 b)) (L : Conditions M)
    (u : ∀ k, F.value h (a k) ∈ L x) : F.value h b ∈ L x := by
  let _ := StalkModule.structureAt X.scalars M x
  let P := (L x).comap (combine X.scalars F.s (p := x) trivial)
  rw [F.formula]
  change F.matrix h b ∈ P
  refine Cut.krull_rows (c := X.scalarAt x) (IsLocalRing.maximalIdeal (X.LocalRing x))
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top P _
    (fun k => F.matrix h b - F.matrix h (a k)) (F.approx h ha) ?_
  intro k
  rw [sub_sub_cancel]
  simp only [F.formula] at u
  exact u k

namespace FrameCover
variable (C : FrameCover M n d) (L : Conditions M)

def constrained : Submodule ℂ C.Family where
  carrier := {a | a ∈ C.compatible ∧ ∀ (i : C.T) (x : X) (h : x ∈ (C.F i).U),
    (C.F i).value h (a i) ∈ L x}
  zero_mem' := by
    refine ⟨C.compatible.zero_mem,?_⟩
    intro i x h
    exact ((C.F i).zero h).symm ▸ (L x).zero_mem
  add_mem' := by
    intro a b ha hb
    refine ⟨C.compatible.add_mem ha.1 hb.1,?_⟩
    intro i x h
    exact ((C.F i).add h (a i) (b i)).symm ▸ (L x).add_mem (ha.2 i x h) (hb.2 i x h)
  smul_mem' := by
    intro z a ha
    refine ⟨C.compatible.smul_mem z ha.1,?_⟩
    intro i x h
    let _ := StalkModule.structureAt X.scalars M x
    change (C.F i).value h (z • a i) ∈ L x
    rw [(C.F i).scaled,← StalkModule.constant_action X.scalars M x]
    exact (L x).smul_mem _ (ha.2 i x h)

abbrev Allowed := ↥(C.constrained L)

theorem constrained_closed : IsClosed (C.constrained L : Set C.Family) := by
  apply IsSeqClosed.isClosed
  intro a b h t
  refine ⟨C.closed.isSeqClosed (fun k => (h k).1) t,?_⟩
  intro i x hx
  exact (C.F i).limit_mem hx (tendsto_pi_nhds.mp t i) L (fun k => (h k).2 i x hx)

instance complete : IsCompletelyMetrizableSpace (C.Allowed L) :=
  (C.constrained_closed L).isCompletelyMetrizableSpace

end FrameCover
end Oka.Grauert.Forster
