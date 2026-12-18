module

public import Oka.RestrictionGenerators

/-! If the same generating sections induce bases of all quotient stalks along the subset, they yield a sheaf isomorphism with a free module on the subspace. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}
variable [Fintype I] (s : I → Sec M U)

omit [Fintype I] in
theorem coefficient_zero (x : P) (r : Coeff (B.induced E).R P)
    (h : coefficient D x r = 0) : (B.induced E).ev x r = 0 := by
  have k : germ (B.induced E).R x.property r = 0 :=
    (iso D x.val).symm.injective (h.trans (map_zero _).symm)
  have e := congrArg (StalkRing.eval (unthick (B.induced E)) x.val) k
  rw [eval_germ,map_zero] at e
  exact e

theorem frame (k : Generates M s)
    (h : ∀ y (hy : y ∈ U), y ∈ E →
      let _ := StalkRing.ring D y
      let _ := structureAt c M y
      Function.Bijective (columns (along D E y) (germs c s hy))) :
    LocalRank.Frame (columnsOn D c E s) := by
  refine ⟨generates D c s k E,?_⟩
  intro P i a e
  funext j
  apply (B.induced E).ext
  intro x
  rw [Pi.zero_apply,map_zero]
  apply coefficient_zero D x
  let _ := StalkRing.ring D x.val.val
  let _ := structureAt c M x.val.val
  have u : x.val.val ∈ U := i x.property
  have t : (fun j => coefficient D x (a j)) = 0 := by
    apply (h _ u x.val.property).1
    rw [map_zero,Components.columns,Fintype.linearCombination_apply]
    have l := congrArg (value D c (M := M) x)
      (show ∑ j, a j • rst (sheaf D c M E) i (columnsOn D c E s j) = 0 from e)
    simp only [map_zero,map_sum,value_smul,value_res] at l
    exact l
  exact congrFun t j

theorem free_iso (k : Generates M s)
    (h : ∀ y (hy : y ∈ U), y ∈ E →
      let _ := StalkRing.ring D y
      let _ := structureAt c M y
      Function.Bijective (columns (along D E y) (germs c s hy))) :
    Nonempty ((sheaf D c M E).over (cut E U) ≅
      SheafOfModules.free (R := (B.induced E).R.over (cut E U)) I) :=
  ⟨trivialization _ (frame D c s k h)⟩
end Oka.Grauert.Restriction
