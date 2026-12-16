module

public import ANNS.ChapterIII.GermGeneration
public import Oka.SectionCalculus

/-! # ANNS III.1.36. Stalkwise generation and mathlib finite type -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Coherence
open ChapterII.SheafModules
open Oka.SiteSections

variable {X : Type} [TopologicalSpace X] {R : RingSheaf X}
    {M : SheafOfModules.{0} R} {U V W : Opens X} {x : X} {I : Type}

open Oka.Transfer (rst ρ rst_smul rst_sum rst_rst rst_zero rr)

theorem agree_near (h : x ∈ U) (k : x ∈ V) (s : Sec M U) (t : Sec M V)
    (e : germ M h s = germ M k t) :
    ∃ W : Opens X, ∃ (_ : x ∈ W) (i : W ≤ U) (j : W ≤ V), rst M i s = rst M j t := by
  obtain ⟨W,hw,i,j,he⟩ := TopCat.Presheaf.germ_eq (X := TopCat.of X) M.val.presheaf x h k s t e
  exact ⟨W,hw,i.le,j.le,he⟩

theorem equal_coeff (h : x ∈ U) (k : x ∈ V) (a : Coeff R U) (b : Coeff R V)
    (e : germR R h a = germR R k b) :
    ∃ W : Opens X, ∃ (_ : x ∈ W) (i : W ≤ U) (j : W ≤ V), ρ R i a = ρ R j b := by
  obtain ⟨W,hw,i,j,he⟩ := TopCat.Presheaf.germ_eq (X := TopCat.of X) R.obj x h k a b e
  exact ⟨W,hw,i.le,j.le,he⟩

theorem germR_res (i : W ≤ U) (h : x ∈ W) (a : Coeff R U) :
    germR R h (ρ R i a) = germR R (i h) a :=
  TopCat.Presheaf.germ_res_apply (X := TopCat.of X) R.obj (homOfLE i) x h a

theorem germ_res (i : W ≤ U) (h : x ∈ W) (s : Sec M U) :
    germ M h (rst M i s) = germ M (i h) s := germ_cut i h s

theorem germ_sum [Fintype I] (s : I → Sec M U) (i : W ≤ U)
    (h : x ∈ W) (b : I → Coeff R W) :
    germ M h (∑ l, b l • rst M i (s l)) =
      ∑ l, germR R h (b l) • germ M (i h) (s l) := by
  rw [map_sum]
  simp only [germ_act, germ_res]

/-- A prescribed tuple generates all stalks exactly when every section has
local expressions in these generators. No surjectivity on a prescribed open
set is part of the criterion. -/
theorem spans_iff_local [Fintype I] (s : I → Sec M U) :
    Spans M s ↔ ∀ (W : Opens X) (_ : W ≤ U) (t : Sec M W) (q : X), q ∈ W →
      ∃ (T : Opens X) (j : T ≤ W) (i : T ≤ U), q ∈ T ∧
        ∃ a : I → Coeff R T, (∑ l, a l • rst M i (s l)) = rst M j t := by
  rw [spans_iff]
  constructor
  · intro hs W w t y hy
    obtain ⟨a,ha⟩ := hs y (w hy) (germ M hy t)
    obtain ⟨V,v,k,b,hb⟩ := coefficient_representatives hy a
    have e : germ M k (∑ l, b l • rst M (v.trans w) (s l)) = germ M hy t := by
      rw [germ_sum]
      simpa only [hb] using ha
    obtain ⟨T,ht,j,i,eq⟩ := agree_near k hy _ _ e
    refine ⟨T,i,i.trans w,ht,fun l ↦ ρ R j (b l),?_⟩
    simpa only [rst_sum, rst_smul, rst_rst] using eq
  · intro hs y hy z
    obtain ⟨W,w,hw,t,rfl⟩ := smaller (M := M) hy z
    obtain ⟨T,j,i,ht,a,ha⟩ := hs W w t y hw
    refine ⟨fun l ↦ germR R ht (a l),?_⟩
    exact (germ_sum s i ht a).symm.trans ((congrArg (germ M ht) ha).trans (germ_res j ht t))

/-- This implication uses actual simultaneous representatives of the coefficients. -/
theorem isFiniteType_of_local (h : LocallyFinitelyGenerated M) : M.IsFiniteType := by
  apply isFiniteType_of_generators
  intro p
  obtain ⟨V,hp,r,s,hs⟩ := h p
  have hh : ∀ (W : Over V) (t : Sec M W.left) (q : X), q ∈ W.left →
      ∃ (T : Over V) (f : T ⟶ W), q ∈ T.left ∧
        res M f.left t ∈ Submodule.span (Coeff R T.left)
          (Set.range (fun i ↦ res M T.hom (s i))) := by
    intro W t q hq
    obtain ⟨T,j,i,hqT,a,ha⟩ := (spans_iff_local s).mp hs W.left W.hom.le t q hq
    exact ⟨Over.mk (homOfLE i), Over.homMk (homOfLE j), hqT,
      (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨a,ha⟩⟩
  exact ⟨V,hp,generatingSections_over_of_locally_span M V s hh,⟨inferInstanceAs (Finite (Fin r))⟩⟩

theorem local_of_isFiniteType (h : M.IsFiniteType) : LocallyFinitelyGenerated M := by
  intro p
  obtain ⟨V,hp,I,fi,s,hs⟩ := getSections M h p
  exact ⟨V,hp,of_finite_family s ((spans_iff_local s).mpr hs)⟩

theorem locallyFinitelyGenerated_iff (M : SheafOfModules.{0} R) :
    LocallyFinitelyGenerated M ↔ M.IsFiniteType :=
  ⟨isFiniteType_of_local, local_of_isFiniteType⟩

end ANNS.ChapterIII.Coherence
