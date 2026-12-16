import ANNS.ChapterII.CechBoundarySigns

open CategoryTheory TopologicalSpace ANNS.ChapterII.OrderedCech

universe u
variable {X : TopCat.{u}} {ι κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    {T : ShortComplex (AbSheaf X)} (h : T.ShortExact) (hl : Leray T.X₁ U)

include h hl

example : (coeffSequence U T).ShortExact := coeff_short_exact U T h hl

example (n : ℕ) (c : C T.X₃.obj U n) (hc : coboundary T.X₃.obj U n c = 0) :
    ∃ (b : C T.X₂.obj U n) (a : C T.X₁.obj U (n+1)) (ha : coboundary T.X₁.obj U (n+1) a = 0),
      (coeffMap U T.g).f n b = c ∧ (coeffMap U T.f).f (n+1) a = coboundary T.X₂.obj U n b ∧
      connecting h hl n (cechClass (F := T.X₃) n c hc) = cechClass (F := T.X₁) (n+1) a ha := by
  obtain ⟨b,hb⟩ := exists_lift h hl n c
  obtain ⟨a,ha,he,hd⟩ := remark_3_80 h hl n c hc b hb
  exact ⟨b,a,ha,hb,he,hd⟩

example (r : Refinement U V) (hv : Leray T.X₁ V) (n : ℕ) :
    connecting h hl n ≫ onH T.X₁.obj r (n+1) =
      onH T.X₃.obj r n ≫ connecting h hv n :=
  connecting_refine h hl r hv n
