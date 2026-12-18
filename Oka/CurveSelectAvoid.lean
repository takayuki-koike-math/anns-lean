module

public import Oka.CurveSelectComponent

/-! Successive level sets reduce the exceptional set to an isolated point and leave the ambient slice of positive dimension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka Oka.Grauert Oka.Transfer Oka.Stein Oka.AnalyticSheaf
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.CurveSelection
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 121000
open AnalyticSpace AnalyticDimension AnalyticSets Constructible
open scoped ENat Topology
variable {X Y Z W : AnalyticSpace} {E F K S T : Set X} {p : X} {U : Opens X}
variable {d n : ℕ} {f : X ⟶ Y} (H : IsStein X.A)

include H

theorem avoid (a : AnalyticSubset X.A E) (b : AnalyticSubset X.A F)
    (u : p ∈ E) (hd : localDim X.A F p ≤ d)
    (h : (d : WithBot ℕ∞) < localDim X.A E p) :
    ∃ C ⊆ E, AnalyticSubset X.A C ∧ p ∈ C ∧ 0 < localDim X.A C p ∧
      ∀ᶠ x in 𝓝 p, x ∈ C → x ∈ F → x = p := by
  induction d generalizing E F with
  | zero =>
    rw [Nat.cast_zero] at hd h
    refine ⟨E,Subset.rfl,a,u,h,?_⟩
    filter_upwards [(isolated_iff X.atlas b p).mpr hd] with x e _ using e
  | succ d ih =>
    obtain ⟨s,l⟩ := simultaneous X.atlas H b
    let A := {x | X.A.val s x = X.A.val s p}
    have t : AnalyticSubset X.A A := level X.atlas s _
    have r : (d : WithBot ℕ∞) < localDim X.A (E ∩ A) p :=
      (higher_iff X.atlas H a u d).mp h s
    obtain ⟨C,i,c,w,e,v⟩ := ih (AnalyticSets.inter a t) (AnalyticSets.inter b t)
      ⟨u,rfl⟩ (l p d hd) r
    refine ⟨C,i.trans inter_subset_left,c,w,e,?_⟩
    filter_upwards [v] with x z m n using z m ⟨n,(i m).2⟩

theorem positive_slice (a : AnalyticSubset X.A E) (b : AnalyticSubset X.A F)
    (v : p ∈ closure (E \ F)) (l : p ∉ E \ F) :
    ∃ C ⊆ E, AnalyticSubset X.A C ∧ p ∈ C ∧ 0 < localDim X.A C p ∧
      ∀ᶠ x in 𝓝 p, x ∈ C → x ∈ F → x = p := by
  obtain ⟨D,i,g,z,y,f⟩ := component a b v l
  obtain ⟨d,r⟩ := localDim_finite X.atlas (show p ∈ D ∩ F from ⟨z,y⟩)
  have t : (d : WithBot ℕ∞) < localDim X.A D p := by
    rw [r,← Nat.cast_one (R := WithBot ℕ∞),← Nat.cast_add] at f
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self d)) f
  obtain ⟨C,u,c,w,e,q⟩ := avoid H g (AnalyticSets.inter g b) z r.le t
  refine ⟨C,u.trans i,c,w,e,?_⟩
  filter_upwards [q] with x m k h using m k ⟨u k,h⟩
end Oka.Grauert.AnalyticSpace.CurveSelection
