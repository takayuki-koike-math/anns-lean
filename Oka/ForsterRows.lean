module

public import Oka.ForsterSelection
public import Oka.ForsterNakayama

/-! The chosen global parameters span the free coefficient rows at all stalks of each chart. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

namespace Frame

variable (F : Frame M n)

def center (h : x ∈ F.U) : F.D := loc (F.P.image ⟨x,h⟩)

theorem residue_matrix (h : x ∈ F.U) (a : F.Row) (j : Fin n) :
    X.residue x (F.matrix h a j) = F.vector a (F.center h) j :=
  (F.P.eval ⟨x,h⟩ (a j)).trans ((a j).function_apply (F.center h)).symm

theorem span {J : Type} [Fintype J] (h : x ∈ F.U) (a : J → F.Row)
    (e : Submodule.span ℂ (Set.range fun k => F.vector (a k) (F.center h)) = ⊤) :
    Submodule.span (X.LocalRing x) (Set.range fun k => F.matrix h (a k)) = ⊤ := by
  apply span_residue (X.residue x) (X.scalarAt x) (X.residue_scalar x)
    (fun _ => (maximal_iff _ _).mpr)
  simp only [F.residue_matrix]
  exact e

end Frame

theorem FrameCover.full (C : FrameCover M n d) :
    ∃ a : Fin (n+d) → C.Parameters, ∀ (i : C.T) (x : X) (h : x ∈ (C.F i).U),
      Submodule.span (X.LocalRing x)
        (Set.range fun k => (C.F i).matrix h ((a k).val i)) = ⊤ := by
  obtain ⟨a,ha⟩ := C.selection
  exact ⟨a,fun i _ h => (C.F i).span h _ (ha i _ ((C.F i).center h).property)⟩
end Oka.Grauert.Forster
