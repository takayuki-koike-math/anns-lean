module

public import ANNSUedaBridge.GermChange

/-! # ANNS IV.6.8. Subsheaves specified by constraints on values. -/

@[expose] public section
open Set Function CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
namespace ANNS.ChapterIV.GermCohomology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
attribute [local instance] has_ext
variable {Y : Type} [TopologicalSpace Y]
    {E B : Y → Type} [∀ p, AddCommGroup (E p)] [∀ p, AddCommGroup (B p)]
    {I J K : Type}

namespace Coeff

variable (P : Coeff E) (D : ∀ p,AddSubgroup (E p))

/-- Cut out a subsheaf by subgroup membership at each point. -/
def cut : Coeff E where
  pred f := P.pred f ∧ ∀ p, f p ∈ D p.val
  res i f h := ⟨P.res i f h.1,fun p => h.2 ⟨p.val,i.le p.property⟩⟩
  locality f h := by
    refine ⟨P.locality f ?_,fun p => ?_⟩
    · intro p
      obtain ⟨V,hp,i,a,_⟩ := h p
      exact ⟨V,hp,i,a⟩
    obtain ⟨V,hp,i,_,a⟩ := h p
    exact a ⟨p.val,hp⟩
  zero_mem U := ⟨P.zero_mem U,fun p => (D p.val).zero_mem⟩
  add_mem hf hg := ⟨P.add_mem hf.1 hg.1,
    fun p => (D p.val).add_mem (hf.2 p) (hg.2 p)⟩
  neg_mem hf := ⟨P.neg_mem hf.1,fun p => (D p.val).neg_mem (hf.2 p)⟩

def kernel (e : ∀ p, E p →+ B p) := P.cut fun p => (e p).ker

end Coeff

end
end ANNS.ChapterIV.GermCohomology
