module

public import ANNSUedaBridge.TraceIso

/-! # ANNS IV.6.9. Lifting a germ cocycle to an actual finite ambient cover by II.3.115. -/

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

open TopCat.Presheaf
open ANNS.ChapterII.OrderedCech.Comparison.Trace
variable {X : TopCat.{0}} {Z : Set X} {E : Z → Type} [∀ p, AddCommGroup (E p)]
    {F : AbSheaf X} {P : Coeff E}

namespace Realization
variable (D : Realization F P) {U V : Opens X} {W : Opens (TopCat.of Z)}

variable {I : Type} {B : I → Opens X} {T : I → Opens (TopCat.of Z)}

theorem restrict_value {n : ℕ} (a : A F B n) (t : Fin (n+1) → I) :
    cm _ D.iso.hom n (onC Z F B n a) t = D.trace (meet B t) (a t) :=
  D.iso_onSec _

include D in
theorem lift [Trace.PointSeparated Z] (hc : IsCompact Z) (c : Cycle P T) :
    ∃ (J : Type) (_ : Finite J) (U : J → Opens X) (_ : Z ⊆ (iSup U : Opens X))
      (r : Refinement T (tr Z ∘ U)) (a : A F U 1), d F U 1 a = 0 ∧
        ∀ (t : Fin 2 → J) (p : tr Z (meet U t)),
          (D.trace (meet U t) (a t)).val p = c.val (r.index (t 0)) (r.index (t 1)) p.val
            (r.le _ (p.property 0)) (r.le _ (p.property 1)) := by
  let y := cm T D.iso.inv 1 c.edges
  have hy : d (Trace.inv Z F) T 1 y = 0 := by unfold y; rw [d_cm,c.closed,map_zero]
  obtain ⟨J,hJ,U,hU,r,_,a,ha,e⟩ :=
    lemma_3_115_iii hc c.total y hy (fun _ => ⊤) (fun _ _ _ => trivial)
  refine ⟨J,hJ,U,hU,r,a,ha,?_⟩
  have he := congrArg (cm (tr Z ∘ U) D.iso.hom 1) e
  unfold y at he
  rw [cm_pull,cm_comp,D.iso.inv_hom_id,cm_id] at he
  intro t p
  have hv := (D.restrict_value a t).symm.trans (congrFun he t)
  exact congrArg (fun b : P.group (tr Z (meet U t)) => b.val p) hv

end Realization

end
end ANNS.ChapterIV.GermCohomology
