module

public import Oka.AnalyticSpaceTensorUniversal

/-! Bilinear pairings of sheaves induce well-defined pairings of germs, using simultaneous local representatives. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule


namespace Tensor
variable {W X Y Z : AnalyticSpace} {U V : Opens X}
variable {M N P L M' N' : SheafOfModules.{0} X.R}
variable {x : X}

theorem common_pair (s : G X.scalars M x) (t : G X.scalars N x) :
    ∃ (U : Opens X) (h : x ∈ U) (m : Sec M U) (n : Sec N U),
      ComplexStalk.germ X.scalars M h m = s ∧ ComplexStalk.germ X.scalars N h n = t := by
  obtain ⟨V,_,l,b,rfl⟩ := ComplexStalk.repr s (show x ∈ (⊤ : Opens X) from trivial)
  obtain ⟨U,i,h,n,rfl⟩ := ComplexStalk.repr t l
  exact ⟨U,h,rst M i b,n,at_res X.scalars i h b,rfl⟩

theorem common_three (s : G X.scalars M x) (t : G X.scalars N x) (u : G X.scalars P x) :
    ∃ (U : Opens X) (h : x ∈ U) (m : Sec M U) (n : Sec N U) (p : Sec P U),
      ComplexStalk.germ X.scalars M h m = s ∧ ComplexStalk.germ X.scalars N h n = t ∧
        ComplexStalk.germ X.scalars P h p = u := by
  obtain ⟨V,l,b,c,rfl,rfl⟩ := common_pair s t
  obtain ⟨U,i,h,p,rfl⟩ := ComplexStalk.repr u l
  exact ⟨U,h,rst M i b,rst N i c,p,at_res X.scalars i h b,at_res X.scalars i h c,rfl⟩

theorem common_smul (a : stalk X.R x) (s : G X.scalars M x) (t : G X.scalars N x) :
    ∃ (U : Opens X) (h : x ∈ U) (r : Coeff X.R U) (m : Sec M U) (n : Sec N U),
      StalkRing.germ X.R h r = a ∧ ComplexStalk.germ X.scalars M h m = s ∧
        ComplexStalk.germ X.scalars N h n = t := by
  obtain ⟨V,l,b,c,rfl,rfl⟩ := common_pair s t
  obtain ⟨U,i,h,r,rfl⟩ := StalkRing.repr a l
  exact ⟨U,h,r,rst M i b,rst N i c,rfl,at_res X.scalars i h b,at_res X.scalars i h c⟩

namespace Pairing
variable (b : Pairing M N P)
include b in
theorem agree {h : x ∈ U} {k : x ∈ V} {s : Sec M U} {t : Sec N U}
    {a : Sec M V} {c : Sec N V}
    (e : ComplexStalk.germ X.scalars M h s = ComplexStalk.germ X.scalars M k a)
    (d : ComplexStalk.germ X.scalars N h t = ComplexStalk.germ X.scalars N k c) :
    ComplexStalk.germ X.scalars P h (b.app s t) =
      ComplexStalk.germ X.scalars P k (b.app a c) := by
  obtain ⟨W,hw,i,j,he⟩ := ComplexStalk.common e
  obtain ⟨L,hl,r,u,hd⟩ := ComplexStalk.common d
  let l : W ⊓ L ≤ W := inf_le_left
  let m : W ⊓ L ≤ L := inf_le_right
  have hx : x ∈ W ⊓ L := ⟨hw,hl⟩
  have eq : rst M (m.trans r) s = rst M (m.trans u) a := by
    rw [show m.trans r = l.trans i from rfl,show m.trans u = l.trans j from rfl,
      ← rst_rst M l i,← rst_rst M l j,he]
  rw [← at_res X.scalars (m.trans r) hx,← at_res X.scalars (m.trans u) hx (b.app a c),
    b.res,b.res,eq,← rst_rst N m r,← rst_rst N m u,hd]

theorem defined (s : G X.scalars M x) (t : G X.scalars N x) :
    ∃ y : G X.scalars P x, ∀ (U : Opens X) (h : x ∈ U) (m : Sec M U) (n : Sec N U),
      ComplexStalk.germ X.scalars M h m = s → ComplexStalk.germ X.scalars N h n = t →
        y = ComplexStalk.germ X.scalars P h (b.app m n) := by
  obtain ⟨U,h,m,n,rfl,rfl⟩ := common_pair s t
  exact ⟨_,fun _ _ _ _ e d => b.agree e.symm d.symm⟩

def value (s : G X.scalars M x) (t : G X.scalars N x) := (b.defined s t).choose

theorem on_germs (h : x ∈ U) (s : Sec M U) (t : Sec N U) :
    b.value (ComplexStalk.germ X.scalars M h s) (ComplexStalk.germ X.scalars N h t) =
      ComplexStalk.germ X.scalars P h (b.app s t) :=
  (b.defined _ _).choose_spec U h s t rfl rfl
end Pairing
end Tensor
end Oka.Grauert.AnalyticSpace
