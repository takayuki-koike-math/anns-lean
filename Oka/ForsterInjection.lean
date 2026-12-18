module

public import Oka.ForsterAtPoint
public import Oka.AnalyticSpaceSplitStein
public import Oka.StalkOpenEquiv
public import Oka.RingedArrowSemilinear

/-! For an inducing map each stalk of the direct image at an image point injects into the upstairs stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank StalkModule
variable {X Y : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}
variable {U Q : Opens X} {V W : Opens Y} {I : Type} [Fintype I]

theorem direct_injective (f : X ⟶ Y) (h : Topology.IsInducing f.base) (x : X) :
    Function.Injective (Ringed.toGerm (N := M) f.lift.σ Y.scalars X.scalars x) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨V,_,hv,s,rfl⟩ := ComplexStalk.repr z
    (show f.base x ∈ (⊤ : Opens Y) from trivial)
  rw [Ringed.toGerm_germ] at hz
  obtain ⟨W,hw,j,e⟩ := ComplexStalk.vanishes hz
  obtain ⟨L,t,l⟩ := Filter.mem_comap.mp ((h.nhds_eq_comap x) ▸ W.isOpen.mem_nhds hw :
    (W : Set X) ∈ Filter.comap f.base (𝓝 (f.base x)))
  obtain ⟨K,k,o,v⟩ := mem_nhds_iff.mp t
  let P : Opens Y := V ⊓ ⟨K,o⟩
  let i : P ≤ V := inf_le_left
  have hp : f.base x ∈ P := ⟨hv,v⟩
  let b : pre f.base P ≤ W := fun y hy => l (k (show f.base y ∈ P from hy).2)
  have a : rst (push f.lift.σ M) i s = 0 := by
    apply (upstairs f.lift.σ M P).injective
    rw [map_zero]
    have r := congrArg (rst M b) e
    rw [rst_rst,rst_zero] at r
    exact r
  rw [← ComplexStalk.at_res Y.scalars i hp,a,ComplexStalk.at_zero]
end Oka.Grauert.Forster
