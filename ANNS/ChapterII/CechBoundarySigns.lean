module

public import ANNS.ChapterII.CechLiftIndependence

/-! # ANNS II.3.80. The signs of the boundary in degrees zero and one -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

variable {U : ι → Opens X} {V : κ → Opens X} {W : τ → Opens X}

set_option maxHeartbeats 900000

theorem coeff_part {F G : AbSheaf X} (f : F ⟶ G) {n : ℕ} (c : C F.obj U n)
    (t : Fin (n+1) → ι) {D : Opens X} (d : D ≤ meet U t) :
    f.hom.app (op D) (part F.obj U c t d) = part G.obj U ((coeffMap U f).f n c) t d :=
  ConcreteCategory.congr_hom (f.hom.naturality (homOfLE d).op) (c t)

variable {T : ShortComplex (AbSheaf X)} (h : T.ShortExact) (hl : Leray T.X₁ U)

theorem remark_3_80_zero (s : S T.X₃.obj ⊤) (b : C T.X₂.obj U 0)
    (hb : (coeffMap U T.g).f 0 b = augmentation T.X₃ U s) :
    ∃ (a : C T.X₁.obj U 1) (ha : coboundary T.X₁.obj U 1 a = 0),
      (∀ (j k : ι) (D : Opens X) (hj : D ≤ U j) (hk : D ≤ U k),
        T.f.hom.app (op D) (edge T.X₁.obj U a j k hj hk) =
          point T.X₂.obj U b k hk - point T.X₂.obj U b j hj) ∧
      connecting h hl 0 (cechClass (F := T.X₃) 0 _ (augmentation_closed T.X₃ U s)) =
        cechClass (F := T.X₁) 1 a ha := by
  obtain ⟨a,ha,he,hc⟩ := remark_3_80 h hl 0 _ (augmentation_closed T.X₃ U s) b hb
  refine ⟨a,ha,?_,hc⟩
  intro j k D hj hk
  unfold edge
  rw [coeff_part,he]
  exact delta_zero T.X₂.obj U b j k hj hk

theorem remark_3_80_one (c : C T.X₃.obj U 1) (hc : coboundary T.X₃.obj U 1 c = 0)
    (b : C T.X₂.obj U 1) (hb : (coeffMap U T.g).f 1 b = c) :
    ∃ (a : C T.X₁.obj U 2) (ha : coboundary T.X₁.obj U 2 a = 0),
      (∀ (j k l : ι) (D : Opens X) (hj : D ≤ U j) (hk : D ≤ U k) (hl : D ≤ U l),
        T.f.hom.app (op D) (part T.X₁.obj U a ![j,k,l] (by
          intro x hx i
          fin_cases i
          · exact hj hx
          · exact hk hx
          · exact hl hx)) =
        edge T.X₂.obj U b k l hk hl - edge T.X₂.obj U b j l hj hl +
          edge T.X₂.obj U b j k hj hk) ∧
      connecting h hl 1 (cechClass (F := T.X₃) 1 c hc) =
        cechClass (F := T.X₁) 2 a ha := by
  obtain ⟨a,ha,he,hd⟩ := remark_3_80 h hl 1 c hc b hb
  refine ⟨a,ha,?_,hd⟩
  intro j k l D hj hk hl
  rw [coeff_part,he]
  exact delta_one T.X₂.obj U b j k l hj hk hl

end OrderedCech

end ANNS.ChapterII
