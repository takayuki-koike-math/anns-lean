module

public import ANNS.ChapterII.CompactTraceLocal
public import ANNS.ChapterII.CompactTraceCochain

/-! # II.3.115(i–ii). Lifting and killing cochains near a compact set

All covers are ordered and repeated indices are allowed. The neighborhood
is the union of the final family. The bound B gives the prescribed ambient
open for each element of the relative cover. It can always be set to ⊤.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.Trace

universe u

variable {X : TopCat.{u}} {ι κ : Type u} {n : ℕ}

variable {Z : Set X} {F : AbSheaf X}
    {W : ι → Opens (TopCat.of Z)} {V : ι → Opens X}

/-- Simultaneously represent all components by ambient sections, leaving
the choice of an ambient cover for the shrinking step. -/
theorem tuple_lifts [Trace.PointSeparated Z] (hZ : IsCompact Z) (hw : iSup W = ⊤)
    (c : A (inv Z F) W n) :
    ∃ (J : Type u) (_ : Finite J) (T : J → Opens (TopCat.of Z))
      (_ : iSup T = ⊤) (r : Refinement W T) (D : (Fin (n+1) → J) → Opens X),
      (∀ t, meet T t ≤ tr Z (D t)) ∧ ∀ t, CanLift Z F (c (r.index ∘ t)) (D t) := by
  let : T2Space (TopCat.of Z) := Trace.space_T2 Z
  let : CompactSpace (TopCat.of Z) := isCompact_iff_compactSpace.mp hZ
  let Λ (t : Fin (n+1) → ι) := {U : Opens X // CanLift Z F (c t) U}
  have : ∀ t, Nonempty (Λ t) := fun t ↦ ⟨⟨⊥,canLift_bot (c t)⟩⟩
  obtain ⟨J,hJ,T,hT,r,_,ht⟩ := lemma_3_116 hw (Λ := Λ)
    (fun _ i ↦ tr Z i.val) (fun t ↦ canLift_cover (c t))
  choose d hd using ht
  exact ⟨J,hJ,T,hT,r,fun t ↦ (d t).val,hd,fun t ↦ (d t).property⟩

theorem lemma_3_115_i [Trace.PointSeparated Z] (hZ : IsCompact Z) (hw : iSup W = ⊤)
    (c : A (inv Z F) W n) (B : ι → Opens X) (hb : ∀ i, W i ≤ tr Z (B i)) :
    ∃ (J : Type u) (_ : Finite J) (U : J → Opens X) (_ : Z ⊆ (iSup U : Opens X))
      (r : Refinement W (tr Z ∘ U)), (∀ j, U j ≤ B (r.index j)) ∧
        ∃ a : A F U n, onC Z F U n a = pull (inv Z F).obj r n c := by
  obtain ⟨J,hJ,T,hT,r,D,ht,hd⟩ := tuple_lifts hZ hw c
  choose P hp he using fun j ↦ extend ((r.le j).trans (hb _))
  have ep : tr Z ∘ P = T := funext he
  have hc := (tr_cover_iff Z P).mp (ep ▸ hT)
  obtain ⟨U,hu,hp',hd'⟩ := shrink hZ P hc D (by rw [ep]; exact ht)
  let s : Refinement W (tr Z ∘ U) :=
    ⟨r.index,fun j ↦ (tr_mono Z (hp' j)).trans ((he j).le.trans (r.le j))⟩
  refine ⟨J,hJ,U,hu,s,fun j ↦ (hp' j).trans (hp j),?_⟩
  have ex (t : Fin (n+1) → J) : ∃ b : S F.obj (meet U t), onSec Z F (meet U t) b =
      res (inv Z F).obj (refine_le s t) (c (s.index ∘ t)) := by
    obtain ⟨h,b,e⟩ := hd t
    refine ⟨res F.obj (hd' t) b,?_⟩
    rw [onSec_res,e,res_res]
    rfl
  choose a ha using ex
  exact ⟨a,funext ha⟩

/-- If the relative cover already refines a prescribed ambient cover, the
new ambient cover refines it by the composite index function. -/
theorem lift_refining [Trace.PointSeparated Z] (hZ : IsCompact Z) (hw : iSup W = ⊤)
    (c : A (inv Z F) W n) {B : κ → Opens X} (b : Refinement (tr Z ∘ B) W) :
    ∃ (J : Type u) (_ : Finite J) (U : J → Opens X) (_ : Z ⊆ (iSup U : Opens X))
      (r : Refinement W (tr Z ∘ U)) (s : Refinement B U), s.index = b.index ∘ r.index ∧
        ∃ a : A F U n, onC Z F U n a = pull (inv Z F).obj r n c := by
  obtain ⟨J,hJ,U,hu,r,hb,a,ha⟩ := lemma_3_115_i hZ hw c (B ∘ b.index) b.le
  exact ⟨J,hJ,U,hu,r,⟨b.index ∘ r.index,hb⟩,rfl,a,ha⟩

theorem lemma_3_115_ii [Trace.PointSeparated Z] [Finite ι] (hZ : IsCompact Z)
    (hv : Z ⊆ (iSup V : Opens X)) (c : A F V n) (hc : onC Z F V n c = 0) :
    ∃ (U : ι → Opens X) (_ : Z ⊆ (iSup U : Opens X)) (h : ∀ i, U i ≤ V i),
      pull F.obj (V := U) (U := V) ⟨id,h⟩ n c = 0 := by
  choose D hd hl he using fun t ↦
    zero_near_trace (Z := Z) (F := F) (U := meet V t) (c t) (congrFun hc t)
  obtain ⟨U,hu,hv',hd'⟩ := shrink hZ V hv D hd
  refine ⟨U,hu,hv',?_⟩
  funext t
  have h := res_res F.obj (hd' t) (hl t) (c t)
  rw [he,map_zero] at h
  exact h.symm

end ANNS.ChapterII.OrderedCech.Comparison.Trace
