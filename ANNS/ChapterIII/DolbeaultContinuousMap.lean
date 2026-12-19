module

public import ANNS.ChapterIII.DolbeaultQuotient

/-! # ANNS III.2.115. Continuous cochain maps induce continuous maps for the quotient topology -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

set_option maxHeartbeats 1000000
namespace ANNS.ChapterIII.DolbeaultQuotient
open NonnegativeCohomology Topology

variable {F : ℕ → Type} [∀ n, AddCommGroup (F n)] [∀ n, Module ℂ (F n)]
    [∀ n, TopologicalSpace (F n)]
    (D : ∀ n, F n →L[ℂ] F (n+1)) (h : ∀ n, (D (n+1)).comp (D n) = 0)

variable {G : ℕ → Type} [∀ n,AddCommGroup (G n)] [∀ n,Module ℂ (G n)]
    [∀ n,TopologicalSpace (G n)]
    (E : ∀ n,G n →L[ℂ] G (n+1)) (k : ∀ n,(E (n+1)).comp (E n) = 0)
    (f : ∀ n,F n →L[ℂ] G n) (hf : ∀ n x,f (n+1) (D n x) = E n (f n x))

def mapCL (j : ℕ) : Group D h j →L[ℂ] Group E k j where
  toLinearMap := cohomologyMap (delta D) (square D h) (delta E) (square E k)
    (fun i ↦ (f i).toLinearMap) hf j
  cont := by
    apply (quotient_map D h j).continuous_iff.mpr
    let u := cyclesMap (delta D) (delta E) (fun i ↦ (f i).toLinearMap) hf j
    have hu : Continuous u :=
      ((f j).continuous.comp continuous_subtypeVal).subtype_mk (fun v ↦ (u v).property)
    exact (quotient E k j).continuous.comp hu

theorem mapCL_class (j : ℕ) (v : cycles (delta D) j) :
    mapCL D h E k f hf j (quotient D h j v) =
      quotient E k j (cyclesMap (delta D) (delta E) (fun i ↦ (f i).toLinearMap) hf j v) :=
  rfl

end ANNS.ChapterIII.DolbeaultQuotient
