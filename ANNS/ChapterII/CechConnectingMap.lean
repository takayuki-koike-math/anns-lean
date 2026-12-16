module

public import ANNS.ChapterII.CechCoefficientSequence

/-! # ANNS II.3.80. The ordered Čech boundary and independence of all lifts -/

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

open HomologicalComplex

set_option maxHeartbeats 900000

def classOf (K : CochainComplex (ModuleCat.{u} ℤ) ℕ) (i : ℕ)
    (c : K.X i) (hc : K.d i (i+1) c = 0) : K.homology i :=
  K.homologyπ i (K.cyclesMk (i := i) c (i+1) (by simp) hc)

theorem lift_formula (D : ShortComplex (CochainComplex (ModuleCat.{u} ℤ) ℕ))
    (hD : D.ShortExact) (i : ℕ) (c : D.X₃.X i) (hc : D.X₃.d i (i+1) c = 0)
    (b : D.X₂.X i) (hb : D.g.f i b = c) :
    ∃ (a : D.X₁.X (i+1)) (ha : D.X₁.d (i+1) (i+2) a = 0),
      D.f.f (i+1) a = D.X₂.d i (i+1) b ∧
      hD.δ i (i+1) rfl (classOf D.X₃ i c hc) = classOf D.X₁ (i+1) a ha := by
  have e := ((shortExact_iff_degreewise_shortExact D).mp hD (i+1)).exact
  have he : D.g.f (i+1) (D.X₂.d i (i+1) b) = 0 := by
    rw [← ConcreteCategory.comp_apply,← D.g.comm,ConcreteCategory.comp_apply,hb,hc]
  obtain ⟨a,ha⟩ := (ShortComplex.moduleCat_exact_iff _).mp e _ he
  refine ⟨a,?_,ha,?_⟩
  · exact hD.d_eq_zero_of_f_eq_d_apply i (i+1) b a ha (i+2)
  · exact hD.δ_apply i (i+1) rfl c hc b hb a ha (i+2) (by simp)

variable {U : ι → Opens X} {T : ShortComplex (AbSheaf X)}
    (h : T.ShortExact) (hl : Leray T.X₁ U)

def connecting (n : ℕ) : H T.X₃.obj U n ⟶ H T.X₁.obj U (n+1) :=
  (coeff_short_exact U T h hl).δ n (n+1) rfl

def cechClass {F : AbSheaf X} (n : ℕ) (c : C F.obj U n)
    (hc : coboundary F.obj U n c = 0) : H F.obj U n :=
  classOf (complex F.obj U) n c (by rw [coboundary_eq] at hc; exact hc)

include h hl

theorem exists_lift (n : ℕ) (c : C T.X₃.obj U n) :
    ∃ b : C T.X₂.obj U n, (coeffMap U T.g).f n b = c := by
  choose b hb using fun t ↦ leray_lifts h hl n t (c t)
  exact ⟨b,funext hb⟩

theorem remark_3_80 (n : ℕ) (c : C T.X₃.obj U n) (hc : coboundary T.X₃.obj U n c = 0)
    (b : C T.X₂.obj U n) (hb : (coeffMap U T.g).f n b = c) :
    ∃ (a : C T.X₁.obj U (n+1)) (ha : coboundary T.X₁.obj U (n+1) a = 0),
      (coeffMap U T.f).f (n+1) a = coboundary T.X₂.obj U n b ∧
      connecting h hl n (cechClass (F := T.X₃) n c hc) = cechClass (F := T.X₁) (n+1) a ha := by
  obtain ⟨a,ha,he,hd⟩ := lift_formula _ (coeff_short_exact U T h hl) n c
    (by rw [coboundary_eq] at hc; exact hc) b hb
  exact ⟨a,by rw [coboundary_eq]; exact ha,by rw [coboundary_eq]; exact he,hd⟩

end OrderedCech

end ANNS.ChapterII
