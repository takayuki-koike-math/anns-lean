module

public import ANNS.ChapterII.FineDifference
public import Mathlib.Algebra.Homology.ConcreteCategory

/-! # ANNS II.3.67. The cocycle formula for the connecting map of a fine resolution -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MayerVietoris
open SheafModules

open HomologicalComplex
variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    {U V : Opens X} (F : SheafOfModules.{u} R)

theorem fine_row (h : U ⊔ V = ⊤) (hf : IsFine R F) : (row R F U V).ShortExact := by
  refine signed_shortExact_of_pair _ _ _ _ _ (eq_of_pair R F h) (glue_pair R F h) ?_
  intro z
  obtain ⟨a,b,u,v,_,_,_,_,he⟩ := fine_lift R F h hf z
  exact ⟨u,-v,he⟩

variable (K : CochainComplex (SheafOfModules.{u} R) ℕ)

theorem fine_shortExact (h : U ⊔ V = ⊤) (hf : ∀ i, IsFine R (K.X i)) :
    (mv R K U V).ShortExact := by
  apply (shortExact_iff_degreewise_shortExact _).mpr
  intro i
  let T := HomologicalComplex.eval AddCommGrpCat.{u} (ComplexShape.up ℕ) i
  unfold mv
  refine (ShortComplex.shortExact_iff_of_iso (signed_map T _ _ _ _ _)).mpr ?_
  exact fine_row R (K.X i) h (hf i)

local instance identityForget : HasForget₂ Ab.{u} Ab.{u} := ⟨𝟭 _,rfl⟩
local instance identityAdditive : (forget₂ Ab.{u} Ab.{u}).Additive :=
  inferInstanceAs (𝟭 Ab.{u}).Additive
local instance identityHomology : (forget₂ Ab.{u} Ab.{u}).PreservesHomology :=
  inferInstanceAs (𝟭 Ab.{u}).PreservesHomology

def cocycleClass (L : CochainComplex AddCommGrpCat.{u} ℕ) (i : ℕ)
    (c : L.X i) (hc : L.d i (i+1) c = 0) : L.homology i :=
  L.homologyπ i (L.cyclesMk (i := i) c (i+1) (by simp) hc)

/-- For any lift, the differential comes from a global cocycle. Its class
has the positive sign for the order U minus V. -/
theorem connecting_formula (S : ShortComplex (CochainComplex AddCommGrpCat.{u} ℕ))
    (hS : S.ShortExact) (i : ℕ) (c : S.X₃.X i) (hc : S.X₃.d i (i+1) c = 0)
    (b : S.X₂.X i) (hb : S.g.f i b = c) :
    ∃ (a : S.X₁.X (i+1)) (ha : S.X₁.d (i+1) (i+2) a = 0),
      S.f.f (i+1) a = S.X₂.d i (i+1) b ∧
      hS.δ i (i+1) rfl (cocycleClass S.X₃ i c hc) = cocycleClass S.X₁ (i+1) a ha := by
  have e := ((shortExact_iff_degreewise_shortExact S).mp hS (i+1)).exact
  have he : S.g.f (i+1) (S.X₂.d i (i+1) b) = 0 := by
    rw [← AddCommGrpCat.comp_apply,← S.g.comm,AddCommGrpCat.comp_apply,hb,hc]
  obtain ⟨a,ha⟩ := (ShortComplex.ab_exact_iff _).mp e _ he
  refine ⟨a,?_,ha,?_⟩
  · exact hS.d_eq_zero_of_f_eq_d_apply i (i+1) b a ha (i+2)
  · exact hS.δ_apply i (i+1) rfl c hc b hb a ha (i+2) (by simp)

end MayerVietoris

end ANNS.ChapterII
