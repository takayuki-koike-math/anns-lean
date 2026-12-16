module

public import ANNS.ChapterII.DirectFineLeray

/-! # ANNS II.3.102. Computation of the four Leray maps using a chosen resolution -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u v w z r

namespace LerayFive

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
    {D : Type w} [Category.{z} D] [Abelian D] [EnoughInjectives D]
    (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    {R : Type r} [Ring R] (H : D ⥤ ModuleCat.{r} R) [H.Additive] [PreservesFiniteLimits H]

/-- The conditions (P1)–(P3) of II.3.101, applied to a possibly noninjective
resolution. The first acyclicity below uses the composite functor, as is
appropriate for the terms with scalars on the target. -/
structure Usable {A : C} (K : CochainComplex C ℕ) (a : A ⟶ K.X 0) : Prop where
  mono : Mono a
  first : ExactPair a (K.d 0 1)
  exact : ∀ i, K.ExactAt (i+1)
  p1 : ∀ i, definition_3_48 (G ⋙ H) (K.X i)
  p2 : ∀ i, definition_3_48 G (K.X i)
  p3 : ∀ i, definition_3_48 H (G.obj (K.X i))

namespace Usable
open ResolutionCycles
variable {G H} {A : C} {K : CochainComplex C ℕ} {a : A ⟶ K.X 0} (h : Usable G H K a)

def start : ShortComplex C := ShortComplex.mk a (K.toCycles 0 1) (by
  rw [← cancel_mono (K.iCycles 1),Category.assoc,HomologicalComplex.toCycles_i,
    h.first.choose,zero_comp])

omit [PreservesFiniteLimits G] [PreservesFiniteLimits H] in
theorem start_short : h.start.ShortExact where
  mono_f := h.mono
  epi_g := toCycles_epi K 0 (h.exact 0)
  exact := by
    let T := ShortComplex.mk a (K.d 0 1) h.first.choose
    let φ : h.start ⟶ T := ShortComplex.homMk (𝟙 _) (𝟙 _) (K.iCycles 1)
      (by simp [start,T]) (by simp [start,T])
    have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 A))
    have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 (K.X 0)))
    have : Mono φ.τ₃ := inferInstanceAs (Mono (K.iCycles 1))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr h.first.choose_spec

def compositeIso (n : ℕ) :
    ((G ⋙ H).rightDerived n).obj A ≅ (applied (G ⋙ H) K).homology n :=
  proposition_3_49 (G ⋙ H) (K := K) (a := a) ⟨h.mono,h.first,h.exact,h.p1⟩ n

def directIso (n : ℕ) :
    (G.rightDerived n).obj A ≅ (applied G K).homology n :=
  proposition_3_49 G (K := K) (a := a) ⟨h.mono,h.first,h.exact,h.p2⟩ n

abbrev firstMap := firstEdge G H h.start_short (h.p2 0) (h.p1 0) (h.p3 0)
abbrev secondMap := obstruction G H h.start_short (h.p2 0) (h.p1 0) (h.p3 0)
abbrev thirdMap := transgression G H h.start_short (h.p2 0) (h.p3 0)

/-- The last map uses the next row of this same resolution. -/
def fourthMap :=
  outgoing G H h.start_short (h.p3 0)
    (firstEdge G H (row_shortExact K 1 (h.exact 1)) (h.p2 1) (h.p1 1) (h.p3 1) ≫
      (dimensionShift (G ⋙ H) h.start_short (h.p1 0) 1 (Nat.zero_lt_succ _)).hom)

theorem five_term : FiveTerm h.firstMap h.secondMap h.thirdMap h.fourthMap := by
  have := firstEdge_mono G H (row_shortExact K 1 (h.exact 1)) (h.p2 1) (h.p1 1) (h.p3 1)
  unfold firstMap secondMap thirdMap fourthMap
  apply remark_3_102

theorem arrows (p : AcyclicImages G H) :
    h.firstMap = edge₁ G H p A ∧ h.secondMap = epsilon G H p A ∧
      h.thirdMap = tau G H p A ∧ h.fourthMap = edge₂ G H p A := by
  refine ⟨acyclic_first _ _ _ _ _ _ p,acyclic_obstruction _ _ _ _ _ _ p,
    acyclic_transgression _ _ _ _ _ p,?_⟩
  unfold fourthMap
  rw [acyclic_first _ _ _ _ _ _ p]
  exact acyclic_outgoing G H h.start_short (h.p1 0) (h.p3 0) p

end Usable

end LerayFive

end ANNS.ChapterII
