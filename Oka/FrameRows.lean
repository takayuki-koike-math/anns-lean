module

public import Oka.FramePair
public import Oka.FormalComparisonStalk

/-! Finite simultaneous scalar representatives and compatibility with a matrix of sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {U V W T O : Opens Y} {p : Y} {I J K : Type} {n : ℕ}

abbrev row (h : p ∈ U) (a : Row S I U) := StalkRing.germ S h ∘ a

theorem row_cut (i : V ≤ U) (h : p ∈ V) (a : Row S I U) :
    row h (cut i a) = row (i h) a :=
  funext fun _ => StalkRing.restrict S i h _

theorem row_vanishes [Fintype I] {h : p ∈ U} {a : Row S I U} (e : row h a = 0) :
    ∃ (V : Opens Y) (i : V ≤ U), p ∈ V ∧ cut i a = 0 := by
  choose W hw j hj using fun l => StalkRing.vanishes (a := a l) (h := h) (congrFun e l)
  obtain ⟨V,i,hv,k⟩ := refine_all h hw
  refine ⟨V,i,hv,funext fun l => ?_⟩
  change ρ S i (a l) = 0
  rw [← Transfer.rr (k l) (j l),hj,map_zero]

theorem matrix_row [Fintype I] (g : I → Row S J U) (i : V ≤ U) (h : p ∈ V)
    (a : Row S I V) :
    matrix D g (i h) (row h a) = row h (mix g i a) := by
  let _ := StalkRing.ring D p
  funext l
  rw [matrix,columns_row]
  simp only [row,LocalRank.rows,mix,Function.comp_apply,map_sum,map_mul,StalkRing.restrict]

theorem matrix_cut [Fintype I] (g : I → Row S J U) (i : V ≤ U) (h : p ∈ V) :
    matrix D (fun l => cut i (g l)) h = matrix D g (i h) := by
  let _ := StalkRing.ring D p
  unfold matrix
  exact congrArg (columns (R := stalk S p)) (funext fun l => row_cut i h (g l))
end Oka.Grauert.Perfect
