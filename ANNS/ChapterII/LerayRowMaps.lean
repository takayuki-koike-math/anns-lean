module

public import ANNS.ChapterII.LerayComposite

/-! # ANNS II.3.101–102. Maps between the two factorizations -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u v w z r

namespace LerayFive

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
    {D : Type w} [Category.{z} D] [Abelian D]
    (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    {S T : ShortComplex C} (h : S.ShortExact)

variable (k : T.ShortExact) (φ : S ⟶ T)

def mapB : B G h ⟶ B G k :=
  kernel.map _ _ (G.map φ.τ₃) ((G.rightDerived 1).map φ.τ₁)
    (proposition_3_47_iii_zero_naturality G h k φ)

omit [PreservesFiniteLimits G] in
theorem mapB_ι : mapB G h k φ ≫ inclusion G k = inclusion G h ≫ G.map φ.τ₃ :=
  kernel.lift_ι _ _ _

def leftMap : left G h ⟶ left G k :=
  ShortComplex.homMk (G.map φ.τ₁) (G.map φ.τ₂) (mapB G h k φ)
    (by change G.map _ ≫ G.map _ = G.map _ ≫ G.map _
        rw [← G.map_comp,← G.map_comp,φ.comm₁₂])
    (by
      change G.map φ.τ₂ ≫ factorMap G k = factorMap G h ≫ mapB G h k φ
      rw [← cancel_mono (inclusion G k),Category.assoc,Category.assoc,factor_eq,mapB_ι,
        ← Category.assoc,factor_eq,← G.map_comp,← G.map_comp,φ.comm₂₃])

def rightMap : right G h ⟶ right G k :=
  ShortComplex.homMk (mapB G h k φ) (G.map φ.τ₃) ((G.rightDerived 1).map φ.τ₁)
    (mapB_ι G h k φ) (proposition_3_47_iii_zero_naturality G h k φ).symm

section

variable {A A' : C} (f : A ⟶ A')

theorem extend_map : ∃ φ : presentation A ⟶ presentation A', φ.τ₁ = f := by
  let i := Injective.factorThru (f ≫ Injective.ι A') (Injective.ι A)
  have hi : Injective.ι A ≫ i = f ≫ Injective.ι A' := Injective.comp_factorThru _ _
  have he : Injective.ι A ≫ i ≫ (presentation A').g = 0 := by
    rw [← Category.assoc,hi,Category.assoc,cokernel.condition,comp_zero]
  have : Epi (presentation A).g := (short A).epi_g
  exact ⟨ShortComplex.homMk f i ((short A).exact.desc _ he) hi.symm
    ((short A).exact.g_desc _ he).symm,rfl⟩

end

end LerayFive

end ANNS.ChapterII
