module

public import Oka.AnalyticRingStalk

/-! Multiplication of a ring germ with a module germ by choosing representatives on a common open. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.StalkModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf ComplexStalk StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y}
variable {c : ℂ →+* Coeff S ⊤} {M N : SheafOfModules.{0} S}


theorem representatives (z : stalk S p) (x : G c M p) :
    ∃ (U : Opens Y) (h : p ∈ U) (a : Coeff S U) (s : Sec M U),
      StalkRing.germ S h a = z ∧ ComplexStalk.germ c M h s = x := by
  obtain ⟨V,_,hv,b,rfl⟩ := StalkRing.repr z (show p ∈ (⊤ : Opens Y) from trivial)
  obtain ⟨W,i,hw,t,rfl⟩ := ComplexStalk.repr x hv
  exact ⟨W,hw,ρ S i b,t,StalkRing.restrict S i hw b,rfl⟩

theorem common_product {h : p ∈ U} {k : p ∈ V} {a : Coeff S U} {b : Coeff S V}
    {s : Sec M U} {t : Sec M V} (e : StalkRing.germ S h a = StalkRing.germ S k b)
    (d : ComplexStalk.germ c M h s = ComplexStalk.germ c M k t) :
    ComplexStalk.germ c M h (a • s) = ComplexStalk.germ c M k (b • t) := by
  obtain ⟨W,hw,i,j,he⟩ := StalkRing.common e
  obtain ⟨L,hl,r,u,hd⟩ := ComplexStalk.common d
  let l : W ⊓ L ≤ W := inf_le_left
  let m : W ⊓ L ≤ L := inf_le_right
  have hp : p ∈ W ⊓ L := ⟨hw,hl⟩
  have eq : ρ S (m.trans r) a = ρ S (m.trans u) b := by
    rw [show m.trans r = l.trans i from rfl,show m.trans u = l.trans j from rfl,
      ← Transfer.rr l i,← Transfer.rr l j,he]
  rw [← at_res c (m.trans r) hp,← at_res c (m.trans u) hp (b • t),
    rst_smul,rst_smul,eq,← rst_rst M m r,← rst_rst M m u,hd]

theorem product_exists (z : stalk S p) (x : G c M p) :
    ∃ y : G c M p, ∀ (U : Opens Y) (h : p ∈ U) (a : Coeff S U) (s : Sec M U),
      StalkRing.germ S h a = z → ComplexStalk.germ c M h s = x →
        y = ComplexStalk.germ c M h (a • s) := by
  obtain ⟨U,h,a,s,rfl,rfl⟩ := representatives z x
  exact ⟨_,fun _ _ _ _ e d => common_product e.symm d.symm⟩

def act (z : stalk S p) (x : G c M p) := (product_exists z x).choose

theorem act_germ (c : ℂ →+* Coeff S ⊤) (M : SheafOfModules.{0} S)
    (h : p ∈ U) (a : Coeff S U) (s : Sec M U) :
    act (StalkRing.germ S h a) (ComplexStalk.germ c M h s) = ComplexStalk.germ c M h (a • s) :=
  (product_exists _ _).choose_spec U h a s rfl rfl
end Oka.Grauert.StalkModule
