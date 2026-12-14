module

public import ANNS.ChapterI.EllipticNullJets

/-! # Coordinate words and the actual multi-index L² norm

Derivatives by words preserve compact support. Prefix splitting gives
access to every top-order jet without choosing a particular division of
a multi-index.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev

variable {n : ℕ} {K U : Set (Chart n)} {F G : ℕ → Chart n → ℂ}
variable {k l : ℕ}

theorem index_of_word (w : List (Fin n)) {m : ℕ} (h : w.length = m) :
    ∃ α : MultiIndex n m, w.Perm (canonicalWord α) := by
  subst m
  refine ⟨wordIndex w.get,?_⟩
  simpa only [List.ofFn_get] using (canonicalWord_perm w.get).symm

theorem diff_index (hU : IsOpen U) {g : Chart n → ℂ} (hg : ContDiffOn ℝ ∞ g U)
    {w : List (Fin n)} {m : ℕ} {α : MultiIndex n m} (h : w.Perm (canonicalWord α)) :
    EqOn (diff w g) (coordinatePartial (Pi.basisFun ℝ (Fin n)) α g) U :=
  word_perm hU hg (h.map _)

theorem diff_support (w : List (Fin n)) (f : Chart n → ℂ) :
    tsupport (diff w f) ⊆ tsupport f := by
  induction w with
  | nil => exact Subset.rfl
  | cons i w ih =>
    rw [diff_cons]
    exact (tsupport_fderiv_apply_subset ℝ _).trans ih

def wordCut (w : List (Fin n)) (f : Cut n) : Cut n :=
  ⟨SmoothFields.ofContDiff _ _ (diff w f.val.val) (contDiffOn_univ.mp
    (diff_smooth isOpen_univ (SmoothFields.smooth _ _ f.val).contDiffOn _)),
    f.property.of_isClosed_subset (isClosed_tsupport _) (diff_support w f.val.val)⟩

theorem wordCut_apply (w : List (Fin n)) (f : Cut n) :
    (wordCut w f).val.val = diff w f.val.val := rfl

theorem split_jet {m j : ℕ} (α : MultiIndex n j) (hm : m ≤ j) :
    ∃ (β : MultiIndex n m) (w : List (Fin n)), w.length + m = j ∧
      ∀ f : Cut n, jet α f = jet β (wordCut w f) := by
  let v := canonicalWord α
  have hv : v.length = j := canonicalWord_length α
  obtain ⟨β,hβ⟩ := index_of_word (v.take m) (m := m) (by rw [List.length_take,hv,min_eq_left hm])
  refine ⟨β,v.drop m,by rw [List.length_drop,hv]; omega,?_⟩
  intro f
  apply Lp.ext
  filter_upwards [jet_ae α f,jet_ae β (wordCut (v.drop m) f)] with x hx hy
  rw [hx,hy]
  change diff v f.val.val x = _
  conv_lhs => rw [← List.take_append_drop m v,diff_append]
  exact diff_index isOpen_univ (SmoothFields.smooth _ _ (wordCut (v.drop m) f).val).contDiffOn
    hβ (mem_univ x)

end ANNS.EllipticLocal
