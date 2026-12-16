module

public import ANNS.ChapterII.LerayFirstEdge

/-! # ANNS II.3.101–102. The kernel of the transgression -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u v w z r

namespace LerayFive

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

section Exact
variable {D : Type w} [Category.{z} D] [Abelian D] {A B₀ L N : D}

theorem cancel_source (p : A ⟶ B₀) (f : B₀ ⟶ L) (g : L ⟶ N) [Epi p]
    (e : ExactPair (p ≫ f) g) : ExactPair f g := by
  obtain ⟨w,h⟩ := e
  have z : f ≫ g = 0 := by rw [← cancel_epi p,← Category.assoc,w,comp_zero]
  let φ : ShortComplex.mk (p ≫ f) g w ⟶ ShortComplex.mk f g z :=
    ShortComplex.homMk p (𝟙 _) (𝟙 _) (by simp) (by simp)
  have : Epi φ.τ₁ := inferInstanceAs (Epi p)
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 L))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 N))
  exact ⟨z,(ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp h⟩

theorem post_mono (f : A ⟶ B₀) (g : B₀ ⟶ L) (i : L ⟶ N) [Mono i]
    (e : ExactPair f g) : ExactPair f (g ≫ i) := by
  obtain ⟨w,h⟩ := e
  have z : f ≫ g ≫ i = 0 := by rw [← Category.assoc,w,zero_comp]
  let φ : ShortComplex.mk f g w ⟶ ShortComplex.mk f (g ≫ i) z :=
    ShortComplex.homMk (𝟙 _) (𝟙 _) i (by simp) (by simp)
  have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 A))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 B₀))
  have : Mono φ.τ₃ := inferInstanceAs (Mono i)
  exact ⟨z,(ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp h⟩

end Exact

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
    {D : Type w} [Category.{z} D] [Abelian D] [EnoughInjectives D]
    (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    {R : Type r} [Ring R] (H : D ⥤ ModuleCat.{r} R) [H.Additive] [PreservesFiniteLimits H]
    {S T : ShortComplex C} (h : S.ShortExact)
    (ha : definition_3_48 G S.X₂) (hb : definition_3_48 (G ⋙ H) S.X₂)
    (hc : definition_3_48 H (G.obj S.X₂))

section
include ha hb hc

def firstEdge := (first_terms G H h ha hb hc).choose

def obstruction := (first_terms G H h ha hb hc).choose_spec.choose

theorem firstEdge_eq :
    connectingZero H (left_exact G h) ≫ firstEdge G H h ha hb hc =
      H.map (inclusion G h) ≫ connectingZero (G ⋙ H) h :=
  (first_terms G H h ha hb hc).choose_spec.choose_spec.1

theorem obstruction_eq :
    connectingZero (G ⋙ H) h ≫ obstruction G H h ha hb hc = H.map (connectingZero G h) :=
  (first_terms G H h ha hb hc).choose_spec.choose_spec.2.1

theorem firstEdge_mono : Mono (firstEdge G H h ha hb hc) :=
  (first_terms G H h ha hb hc).choose_spec.choose_spec.2.2.1

theorem first_exact : ExactPair (firstEdge G H h ha hb hc) (obstruction G H h ha hb hc) :=
  (first_terms G H h ha hb hc).choose_spec.choose_spec.2.2.2

end

def shift (hc : definition_3_48 H (G.obj S.X₂)) :=
  dimensionShift H (left_exact G h) hc 1 (Nat.zero_lt_succ _)

def transgression (ha : definition_3_48 G S.X₂) (hc : definition_3_48 H (G.obj S.X₂)) :=
  connectingZero H (right_exact G h ha) ≫ (shift G H h hc).hom

theorem second_exact :
    ExactPair (obstruction G H h ha hb hc) (transgression G H h ha hc) := by
  have := connectingZero_epi (G ⋙ H) h hb
  apply cancel_source (connectingZero (G ⋙ H) h)
  rw [obstruction_eq]
  exact post_mono _ _ _ (proposition_3_47_iii_zero H (right_exact G h ha)).2.2.1

end LerayFive

end ANNS.ChapterII
