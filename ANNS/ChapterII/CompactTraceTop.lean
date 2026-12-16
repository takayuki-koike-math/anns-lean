module

public import ANNS.ChapterII.CompactTraceCocycle
public import ANNS.ChapterII.CechGlobalSections

/-! # II.3.112 in degree zero. Sections over a compact subspace

An ambient section vanishing on the trace vanishes on a smaller
neighborhood. To extend a section, lift its degree-zero cocycle, then glue
on the union of the ambient cover.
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

variable {Z : Set X} {F : AbSheaf X} {U V : Opens X}

theorem top_le_tr (h : Z ⊆ (V : Set X)) : ⊤ ≤ tr Z V := fun z _ ↦ h z.property

def restrictTop (Z : Set X) (F : AbSheaf X) (V : Opens X) (h : Z ⊆ (V : Set X)) :
    S F.obj V →+ S (inv Z F).obj ⊤ :=
  (res (inv Z F).obj (top_le_tr h)).comp (onSec Z F V)

theorem restrictTop_res (hu : Z ⊆ (U : Set X)) (hv : Z ⊆ (V : Set X)) (i : U ≤ V)
    (t : S F.obj V) : restrictTop Z F U hu (res F.obj i t) = restrictTop Z F V hv t := by
  unfold restrictTop
  rw [AddMonoidHom.comp_apply,onSec_res,res_res]
  rfl

theorem sections_zero (h : Z ⊆ (V : Set X)) (t : S F.obj V)
    (ht : restrictTop Z F V h t = 0) :
    ∃ (U : Opens X) (_ : Z ⊆ (U : Set X)) (i : U ≤ V), res F.obj i t = 0 := by
  have hz : onSec Z F V t = 0 := by
    have e := congrArg (res (inv Z F).obj (le_top : tr Z V ≤ ⊤)) ht
    unfold restrictTop at e
    rw [AddMonoidHom.comp_apply,res_res,res_id,map_zero] at e
    exact e
  obtain ⟨U,hu,i,hi⟩ := zero_near_trace t hz
  exact ⟨U,fun x hx ↦ hu (x := ⟨x,hx⟩) (h hx),i,hi⟩

theorem glue_top (U : ι → Opens X) (hu : Z ⊆ (iSup U : Opens X))
    (s : S (inv Z F).obj ⊤) (a : A F U 0) (ha : d F U 0 a = 0)
    (he : onC Z F U 0 a = augmentation (inv Z F) (tr Z ∘ U) s) :
    ∃ t : S F.obj (iSup U), restrictTop Z F (iSup U) hu t = s := by
  obtain ⟨t,ht,_⟩ := TopCat.Sheaf.existsUnique_gluing' F U (iSup U)
    (fun i ↦ homOfLE (le_iSup U i)) le_rfl _ ((compatible_iff F U a).mp ha)
  refine ⟨t,?_⟩
  apply TopCat.Sheaf.eq_of_locally_eq' (inv Z F) (tr Z ∘ U) ⊤
    (fun _ ↦ homOfLE le_top) ((tr_cover_iff Z U).mpr hu).ge
  intro i
  have hi : res F.obj (le_iSup U i) t = point F.obj U a i le_rfl := ht i
  change res (inv Z F).obj (le_top : tr Z (U i) ≤ ⊤) (restrictTop Z F _ hu t) =
    res (inv Z F).obj (le_top : tr Z (U i) ≤ ⊤) s
  unfold restrictTop
  rw [AddMonoidHom.comp_apply,res_res]
  refine ((onSec_res Z F (le_iSup U i) t).symm).trans ?_
  rw [hi]
  refine Eq.trans ?_ (restrict_point (inv Z F) (tr Z ∘ U) s i)
  rw [← he]
  exact onSec_res Z F
    (show U i ≤ meet U (fun _ : Fin 1 ↦ i) from fun _ h _ ↦ h) (a (fun _ ↦ i))

theorem sections_onto [Trace.PointSeparated Z] (hZ : IsCompact Z) (F : AbSheaf X)
    (s : S (inv Z F).obj ⊤) :
    ∃ (V : Opens X) (h : Z ⊆ (V : Set X)) (t : S F.obj V), restrictTop Z F V h t = s := by
  let W : PUnit.{u+1} → Opens (TopCat.of Z) := fun _ ↦ ⊤
  have hw : iSup W = ⊤ := top_unique (le_iSup W PUnit.unit)
  obtain ⟨J,_,U,hu,r,_,a,ha,e⟩ := lemma_3_115_iii hZ hw _ (augmentation_closed (inv Z F) W s)
    (fun _ ↦ ⊤) (fun _ _ _ ↦ trivial)
  refine ⟨iSup U,hu,glue_top U hu s a ha (e.trans ?_)⟩
  funext t
  exact res_res (inv Z F).obj (refine_le r t) le_top s

end ANNS.ChapterII.OrderedCech.Comparison.Trace
