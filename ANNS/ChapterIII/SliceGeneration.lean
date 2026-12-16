module

public import ANNS.ChapterIII.LocalFiniteType

/-! # ANNS III.1.36. Finite type on the slice site and on the open subspace -/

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

open Oka.Transfer (rst)
namespace Slice

abbrev ring (R : RingSheaf X) (U : Opens X) : RingSheaf U :=
  (Opens.sheafRestrict (X := TopCat.of X) U).obj R

/-- The equivalence used to view a kernel on the slice as a sheaf on the actual open. -/
abbrev realize (R : RingSheaf X) (U : Opens X) :
    SheafOfModules.{0} (R.over U) ⥤ SheafOfModules.{0} (ring R U) :=
  (Opens.sheafOfModulesEquivOver (X := TopCat.of X) U R).functor

abbrev up (D : Opens U) : Over U := U.overEquivalence.inverse.obj D
abbrev inc {D E : Opens U} (i : D ≤ E) : up D ⟶ up E :=
  U.overEquivalence.inverse.map (homOfLE i)

theorem mem_up {D : Opens U} (x : U) : x.val ∈ (up D).left ↔ x ∈ D := by
  constructor
  · rintro ⟨y,hy,e⟩
    exact (show y = x from Subtype.ext e) ▸ hy
  · exact fun h ↦ ⟨x,h,rfl⟩

theorem every_object (V : Over U) : ∃ D : Opens U, up D = V := by
  obtain ⟨W,i,rfl⟩ := Over.mk_surjective V
  let D := U.overEquivalence.functor.obj (Over.mk i)
  have e : (up D).left = W := le_antisymm
    (fun _ ⟨y,hy,eq⟩ ↦ eq ▸ (show y.val ∈ W from hy))
    (fun y hy ↦ ⟨⟨y,i.le hy⟩,hy,rfl⟩)
  refine ⟨D,?_⟩
  obtain ⟨T,f,hf⟩ := Over.mk_surjective (up D)
  rw [← hf] at e ⊢
  change T = W at e
  subst T
  rw [Subsingleton.elim f i]

theorem every_arrow {D E : Opens U} (g : up D ⟶ up E) :
    ∃ i : D ≤ E, inc i = g :=
  ⟨(U.overEquivalence.inverse.preimage g).le,U.overEquivalence.inverse.map_preimage g⟩

variable (N : SheafOfModules.{0} (R.over U))

theorem local_of_finite (h : N.IsFiniteType) :
    LocallyFinitelyGenerated ((realize R U).obj N) := by
  intro p
  obtain ⟨V,hp,I,fi,s,hs⟩ := getOverSections N h p p.property
  obtain ⟨D,rfl⟩ := every_object V
  let L := (realize R U).obj N
  refine ⟨D,(mem_up p).mp hp,of_finite_family (M := L) (U := D) s ?_⟩
  apply (spans_iff_local _).mpr
  intro W j t y hy
  obtain ⟨T,k,hyT,a,ha⟩ := hs (Over.mk (inc j)) t y ((mem_up y).mpr hy)
  obtain ⟨E,g,rfl⟩ := Over.mk_surjective T
  obtain ⟨B,rfl⟩ := every_object E
  obtain ⟨v,rfl⟩ := every_arrow g
  let hg : up B ⟶ up W := k.left
  obtain ⟨w,hw⟩ := every_arrow hg
  refine ⟨B,w,v,(mem_up y).mp hyT,a,?_⟩
  change (∑ l, a l • res N (inc v) (s l)) = res N (inc w) t
  rw [hw]
  exact ha

theorem finite_of_local (h : LocallyFinitelyGenerated ((realize R U).obj N)) :
    N.IsFiniteType := by
  apply isFiniteType_over_of_generators
  intro p hp
  obtain ⟨D,hpD,r,s,hs⟩ := h ⟨p,hp⟩
  have sp : ∀ (W : Over (up D)) (t : N.val.obj (op W.left)) (q : X), q ∈ W.left.left →
      ∃ (T : Over (up D)) (f : T ⟶ W), q ∈ T.left.left ∧
        res N f.left t ∈ Submodule.span ((R.over U).obj.obj (op T.left))
          (Set.range (fun i ↦ res N T.hom (s i))) := by
    intro W
    obtain ⟨E,g,rfl⟩ := Over.mk_surjective W
    obtain ⟨B,rfl⟩ := every_object E
    obtain ⟨v,rfl⟩ := every_arrow g
    intro t q hq
    let y : U := ⟨q,(up B).hom.le hq⟩
    obtain ⟨A,w,i,hy,a,ha⟩ := (spans_iff_local s).mp hs B v t y ((mem_up y).mp hq)
    exact ⟨Over.mk (inc i),Over.homMk (inc w),(mem_up y).mpr hy,
      (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨a,ha⟩⟩
  exact ⟨up D,(mem_up ⟨p,hp⟩).mpr hpD,overGeneratingSections_of_locally_span N (up D)
    (I := Fin r) s sp,⟨inferInstanceAs (Finite (Fin r))⟩⟩

theorem locallyFinitelyGenerated_iff :
    LocallyFinitelyGenerated ((realize R U).obj N) ↔ N.IsFiniteType :=
  ⟨finite_of_local N,local_of_finite N⟩

theorem finiteType_iff :
    ((realize R U).obj N).IsFiniteType ↔ N.IsFiniteType :=
  (Coherence.locallyFinitelyGenerated_iff _).symm.trans (locallyFinitelyGenerated_iff N)

end Slice
end ANNS.ChapterIII.Coherence
