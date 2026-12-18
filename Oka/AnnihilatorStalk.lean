module

public import Oka.AnnihilatorSections
public import Oka.AnalyticStalkPresentation

/-! The annihilator of a stalk can be tested on, and represented on, a finite generating neighbourhood. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.StalkAnnihilator
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf ComplexStalk StalkModule StalkRing Stein.Thickening LocalRank
variable {Y : Type} [TopologicalSpace Y] {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {I J : Type} [Fintype I] [Fintype J]
variable {M N : SheafOfModules.{0} S}
variable {B : Functions Y} (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)

def atPoint (M : SheafOfModules.{0} S) (p : Y) : Ideal (stalk S p) :=
  let _ := structureAt c M p
  Module.annihilator (stalk S p) (G c M p)

theorem mem_iff (r : stalk S p) : r ∈ atPoint c M p ↔ ∀ x : G c M p, act r x = 0 := by
  let _ := structureAt c M p
  exact Module.mem_annihilator

theorem realize {r : stalk S p}
    (h : r ∈ atPoint c M p) (s : I → Sec M U) (i : V ≤ U) (hp : p ∈ V) :
    ∃ (W : Opens Y) (j : W ≤ V) (hw : p ∈ W) (a : Coeff S W),
      Kills s (j.trans i) a ∧ StalkRing.germ S hw a = r := by
  obtain ⟨Z,k,hz,a,rfl⟩ := StalkRing.repr r hp
  have t (l : I) : ComplexStalk.germ c M hz (a • rst M (k.trans i) (s l)) = 0 :=
    (act_germ c M hz a _).symm.trans ((mem_iff c _).mp h _)
  choose T ht m e using fun l => ComplexStalk.vanishes (t l)
  obtain ⟨W,j,hw,w⟩ := Thickening.refine_all hz ht
  refine ⟨W,j.trans k,hw,ρ S j a,?_,StalkRing.restrict S j hw a⟩
  intro l
  simpa only [rst_rst,rst_smul,rst_zero,rr] using congrArg (rst M (w l)) (e l)

include D in
theorem from_generators {s : I → Sec M U} (hs : Generates M s)
    {i : V ≤ U} {a : Coeff S V} (k : Kills s i a) (hp : p ∈ V) :
    StalkRing.germ S hp a ∈ atPoint c M p := by
  let _ := StalkRing.ring D p
  let _ := structureAt c M p
  have t (l : I) : StalkRing.germ S hp a • germs c s (i hp) l = 0 := by
    change act _ (ComplexStalk.germ c M (i hp) (s l)) = 0
    rw [← ComplexStalk.at_res c i hp,act_germ,k l,ComplexStalk.at_zero]
  apply Module.mem_annihilator.mpr
  intro x
  have hx : x ∈ Submodule.span (stalk S p) (range (germs c s (i hp))) := by
    rw [show Submodule.span (stalk S p) (range (germs c s (i hp))) = ⊤
      from germs_generate c hs (i hp)]
    trivial
  obtain ⟨b,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hx
  rw [Finset.smul_sum]
  exact Finset.sum_eq_zero fun l _ => by rw [smul_comm _ (b l),t l,smul_zero]
end Oka.Grauert.StalkAnnihilator
