module

public import Oka.RestrictionUnit

/-! Local generators restrict to generators over the induced structure sheaf. No closedness assumption on the subset is used. -/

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

abbrev columnsOn (E : Set Y) (s : I → Sec M U) : I → Sec (sheaf D c M E) (cut E U) :=
  fun i => restrict D c E (s i)

theorem restrict_sum (E : Set Y) (s : I → Sec M U) :
    restrict D c E (∑ i, s i) = ∑ i, restrict D c E (s i) :=
  map_sum (additive D c (M := M) E U) s _

theorem generates (k : Generates M s) (E : Set Y) :
    Generates _ (columnsOn D c E s) := by
  intro P i t p hp
  obtain ⟨L,l,hL,V,j,v,hv⟩ := local_rep D c t hp
  have m : V ⊓ U ≤ U := inf_le_right
  have n : V ⊓ U ≤ V := inf_le_left
  obtain ⟨W,w,hw,a,e⟩ := k.expand m (rst M n v) p.val ⟨j hL,i hp⟩
  rw [rst_rst] at e
  let Q := L ⊓ cut E W
  have x : Q ≤ L := inf_le_left
  have y : Q ≤ cut E W := inf_le_right
  let d := fun r => ρ (B.induced E).R y (scalar D E W (a r))
  refine ⟨Q,x.trans l,⟨hL,hw⟩,(Submodule.mem_span_range_iff_exists_fun _).mpr ⟨d,?_⟩⟩
  have eq := congrArg (fun z => rst (sheaf D c M E) y (restrict D c E z)) e
  simp only [restrict_sum,restrict_smul,restrict_res,rst_sum,rst_smul,rst_rst] at eq
  rw [← rst_rst _ x l,hv,rst_rst]
  exact eq
end Oka.Grauert.Restriction
