module

public import Oka.NormalizeDescentConnected
public import Oka.NormalizeModificationDescent
public import Oka.LerayExterior

/-! Connectedness over normal points and uniqueness for finite fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (h : IsModification u)

namespace IsModification

include h

/-- Connectedness theorem for a proper modification above a normal point. -/
theorem connected (n : NormalAt A p) : _root_.IsConnected (Fiber j p) :=
  (h.descends n).connected h.onto

theorem unique_finite (n : NormalAt A p) (e : (Fiber j p).Finite) :
    ∃! y, j y = p := by
  obtain ⟨x,hx⟩ := h.onto p
  exact ⟨x,hx,fun y hy => Leray.finite_single (h.connected n) e _ _ hy hx⟩

theorem injective_at (n : NormalAt A p) (e : (Fiber j p).Finite)
    {z : Y} (hy : j q = p) (hz : j z = p) : q = z :=
  (h.unique_finite n e).unique hy hz

end IsModification
end Oka.Grauert.Normalize
