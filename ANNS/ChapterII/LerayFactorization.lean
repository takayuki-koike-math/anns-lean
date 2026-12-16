module

public import ANNS.ChapterII.DerivedDimensionShift

/-! # ANNS II.3.101–102. The two short exact sequences produced by one acyclic embedding -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u v w z r

namespace LerayFive

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

section Factor
variable {D : Type w} [Category.{z} D] [Abelian D] {A B L N : D}

theorem cancel_target (f : A ⟶ B) (g : B ⟶ L) (i : L ⟶ N) [Mono i]
    (e : ExactPair f (g ≫ i)) : ExactPair f g := by
  obtain ⟨w,h⟩ := e
  have z : f ≫ g = 0 := by rw [← cancel_mono i,Category.assoc,w,zero_comp]
  let φ : ShortComplex.mk f g z ⟶ ShortComplex.mk f (g ≫ i) w :=
    ShortComplex.homMk (𝟙 _) (𝟙 _) i (by simp) (by simp)
  have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 A))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 B))
  have : Mono φ.τ₃ := inferInstanceAs (Mono i)
  exact ⟨z,(ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr h⟩

end Factor

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
    {D : Type w} [Category.{z} D] [Abelian D]
    (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    {S T : ShortComplex C} (h : S.ShortExact)

abbrev B := kernel (connectingZero G h)

abbrev inclusion := kernel.ι (connectingZero G h)

def factorMap : G.obj S.X₂ ⟶ B G h :=
  kernel.lift _ (G.map S.g) (proposition_3_47_iii_zero G h).2.2.1.choose

theorem factor_eq : factorMap G h ≫ inclusion G h = G.map S.g :=
  kernel.lift_ι _ _ _

theorem factor_epi : Epi (factorMap G h) := by
  obtain ⟨_,he⟩ := (proposition_3_47_iii_zero G h).2.2.1
  exact he.epi_kernelLift

abbrev left : ShortComplex D :=
  ShortComplex.mk (G.map S.f) (factorMap G h) (by
    rw [← cancel_mono (inclusion G h),Category.assoc,factor_eq,← G.map_comp,
      S.zero,G.map_zero,zero_comp])

abbrev right : ShortComplex D := ShortComplex.kernelSequence (connectingZero G h)

theorem left_exact : (left G h).ShortExact := by
  obtain ⟨hm,he,_⟩ := proposition_3_47_iii_zero G h
  rw [← factor_eq G h] at he
  obtain ⟨_,hs⟩ := cancel_target _ _ _ he
  exact ShortComplex.ShortExact.mk' hs hm (factor_epi G h)

theorem right_exact (ha : definition_3_48 G S.X₂) : (right G h).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact _) inferInstance
    (connectingZero_epi G h ha)

end LerayFive

end ANNS.ChapterII
