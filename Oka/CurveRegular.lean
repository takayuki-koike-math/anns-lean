module

public import Oka.CurvePunctured

/-! The coordinate acts injectively at free points. On a punctured neighbourhood both torsion and jumps disappear. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W Z : Opens Y} {p : Y} {I J L : Type}
variable {N M : SheafOfModules.{0} B.R}
variable (c : Coordinate B)
open ComplexStalk PowerBound
variable [Fintype I] {s : I → Sec N U}


abbrev mult (M : SheafOfModules.{0} B.R) (p : Y) :=
  scale (unthick B) c.atlas.scalars M p (c.parameter p)

abbrev defect (M : SheafOfModules.{0} B.R) (p : Y) :=
  Module.finrank ℂ ↥(mult c M p).ker

theorem injective_of_independent (hp : p ∈ U) (h : Spans s p) (hi : Independent s p) :
    Function.Injective (mult c N p) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨V,i,hv,a,rfl⟩ := germ_expansion c hp h x
  rw [mult,scale_germ] at hx
  obtain ⟨W,hw,j,he⟩ := vanishes hx
  rw [rst_smul,Transfer.rr,← combine_cut s i j] at he
  let b : Row B.R I W := fun l => ρ B.R le_top (c.parameter p) * ρ B.R j (a l)
  have hb : Equation N s (j.trans i) b := by
    simpa only [Equation,combine,b,cut,mul_smul,← Finset.smul_sum] using he
  obtain ⟨Z,k,hz,hk⟩ := hi _ hw b hb
  have ha (l : I) : ρ B.R (k.trans j) (a l) = 0 := by
    apply c.cancel p
    have e : ρ B.R k (b l) = 0 := congrFun hk l
    simpa only [b,map_mul,Transfer.rr] using e
  rw [← at_res c.atlas.scalars (k.trans j) hz,← combine_cut s i (k.trans j)]
  simp only [combine,cut,ha,zero_smul,Finset.sum_const_zero,at_zero]

theorem injective_of_free {r : ℕ} (h : FreeNear N p r) :
    Function.Injective (mult c N p) := by
  obtain ⟨U,hp,I,fi,s,_,hs⟩ := h
  exact injective_of_independent c hp (spans_of_generates hs.1 p) (hs.independent p)

theorem defect_zero (h : Function.Injective (mult c N p)) : defect c N p = 0 := by
  rw [defect,LinearMap.ker_eq_bot.mpr h]
  simp

theorem generic (h : Coherent B.R N) (p : Y) :
    ∃ (V : Opens Y), p ∈ V ∧ ∃ r ≤ size c N p,
      ∀ y ∈ V, y ≠ p → size c N y = r ∧ Function.Injective (mult c N y) := by
  obtain ⟨V,hv,I,fi,s,_,hs⟩ := punctured c h p
  obtain ⟨U,hu,he⟩ := upper c h.1 p
  obtain ⟨y,hy,hne⟩ := c.other (show p ∈ V ⊓ U from ⟨hv,hu⟩)
  obtain ⟨hg,hi⟩ := hs y hy.1 hne
  refine ⟨V,hv,Fintype.card I,(size_eq c hy.1 hg (Independent.minimal hi)).symm.trans_le
    (he y hy.2),?_⟩
  intro z hz hn
  obtain ⟨hg,hi⟩ := hs z hz hn
  exact ⟨size_eq c hz hg (Independent.minimal hi),injective_of_independent c hz hg hi⟩

end Oka.Grauert.Curve
