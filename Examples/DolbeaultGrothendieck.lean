import ANNS.ChapterIII.DolbeaultGrothendieck

open TopologicalSpace Bundle ANNS.ChapterIII ComplexTangent
open ComplexGeometry ComplexGeometry.HolBundle

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r p q : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)] {P : Presentation A V r}
    {U : Opens X} {x : X}

example (hx : x ∈ U) (g : P.CurrentForm U p (q+1)) (hg : P.currentDbar U p (q+1) g = 0) :
    ∃ W : Opens X,x ∈ W ∧ ∃ h : W ≤ U,∃ f : P.CurrentForm W p q,
      P.currentDbar W p q f = P.restrictCurrent p (q+1) h g := by
  obtain ⟨W,hw,h,solve⟩ := P.lemma_2_114 hx
  exact ⟨W,hw,h,solve g hg⟩

example (hx : x ∈ U) (g : P.Form U p (q+1)) (hg : P.dbar U p (q+1) g = 0) :
    ∃ W : Opens X,x ∈ W ∧ ∃ h : W ≤ U,∃ f : P.Form W p q,
      P.dbar W p q f = P.restrictForm p (q+1) h g := by
  obtain ⟨W,hw,h,solve⟩ := P.lemma_2_114_smooth hx
  exact ⟨W,hw,h,solve g hg⟩

example (g : P.CurrentForm U p 0) (h : P.currentDbar U p 0 g = 0) :
    ∃! f : P.Form U p 0,P.dbar U p 0 f = 0 ∧ P.embedForm U p 0 f = g :=
  P.current_kernel_zero g h

open HolBundle.Presentation.Dolbeault
open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open scoped ContDiff

example [T2Space X] [SigmaCompactSpace X] {n : ℕ} (b : A.Pure n) :
    letI := b.charted
    letI := b.real ∞
    IsFine (Coeff (TopCat.of X)) (weightK P b p q).term :=
  fineK P b p q
