module

public import ANNS.ChapterII.UnderlyingStep

/-! # ANNS II.3.66. Forgetting the module structure preserves derived global sections in every degree. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Underlying

universe u

open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext enough
variable {X : TopCat.{u}} {F G : AbSheaf X} {n : ℕ}

open SheafModules
attribute [local instance] ANNS.ChapterII.sections_additive
variable {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {L M N : SheafOfModules.{u} R} {S T : ShortComplex (SheafOfModules.{u} R)}


def base (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) : Level R 0 where
  equiv M := ((sheafCohomology_zero X R ⊤).app M).toLinearEquiv.toAddEquiv.trans
    (Sheaf.H.equiv₀.{u} ((forgetAb R).obj M) (isTerminalTop (α := Opens X))).symm
  natural {L M} f x := by
    exact (congrArg (Sheaf.H.equiv₀.{u} ((forgetAb R).obj M) (isTerminalTop (α := Opens X))).symm
      (ConcreteCategory.congr_hom ((sheafCohomology_zero X R ⊤).hom.naturality f) x)).trans
      (Sheaf.H.equiv₀_symm_naturality (isTerminalTop (α := Opens X)) ((forgetAb R).map f)
        (((sheafCohomology_zero X R ⊤).hom.app L) x)).symm

abbrev sequence (M : SheafOfModules.{u} R) :=
  ShortComplex.mk (Injective.ι M) (cokernel.π (Injective.ι M)) (cokernel.condition _)

instance injective_sequence (M : SheafOfModules.{u} R) : Injective (sequence M).X₂ :=
  inferInstanceAs (Injective (Injective.under M))

theorem short (M : SheafOfModules.{u} R) : (sequence M).ShortExact := by
  refine ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) ?_ ?_
  · exact inferInstanceAs (Mono (Injective.ι M))
  · exact inferInstanceAs (Epi (cokernel.π (Injective.ι M)))

theorem extend_map (h : S.ShortExact) (T : ShortComplex (SheafOfModules.{u} R))
    [Injective T.X₂] (u : S.X₁ ⟶ T.X₁) : ∃ φ : S ⟶ T, φ.τ₁ = u := by
  have := h.mono_f
  have := h.epi_g
  let v := Injective.factorThru (u ≫ T.f) S.f
  have hv : S.f ≫ v = u ≫ T.f := Injective.comp_factorThru _ _
  have he : S.f ≫ v ≫ T.g = 0 := by rw [← Category.assoc,hv,Category.assoc,T.zero,comp_zero]
  exact ⟨ShortComplex.homMk u v (h.exact.desc _ he) hv.symm (h.exact.g_desc _ he).symm,rfl⟩

def successor (e : Level R n) : Level R (n+1) where
  equiv M := e.shift (short M)
  natural {L M} f z := by
    obtain ⟨φ,hφ⟩ := extend_map (short L) (sequence M) f
    subst f
    exact e.shift_natural (short L) (short M) φ z

def level (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) : (n : ℕ) → Level R n
  | 0 => base R
  | n + 1 => successor (level R n)

/-- Module cohomology of a sheaf and Ext cohomology of its underlying abelian sheaf.
This comparison works on any topological space, without a cover or a choice of scalars. -/
def compare (M : SheafOfModules.{u} R) (q : ℕ) :
    (sheafCohomology X R ⊤ q).obj M ≃+ Sheaf.H ((forgetAb R).obj M) q :=
  (level R q).equiv M

theorem compare_natural (f : L ⟶ M) (q : ℕ) (x : (D R q).obj L) :
    compare M q ((D R q).map f x) = Sheaf.H.map ((forgetAb R).map f) q (compare L q x) :=
  (level R q).natural f x

theorem compare_δ (h : S.ShortExact) (q : ℕ) (x : (D R q).obj S.X₃) :
    compare S.X₁ (q+1) (δ h q x) = δ' h q (compare S.X₃ q x) := by
  obtain ⟨φ,hφ⟩ := extend_map h (sequence S.X₁) (𝟙 S.X₁)
  have hδ := Level.δ_natural h (short S.X₁) φ x
  rw [hφ,CategoryTheory.Functor.map_id,ConcreteCategory.id_apply] at hδ
  change (level R q).shift (short S.X₁) (δ h q x) = _
  rw [hδ,Level.shift_δ,Level.natural,← Level.δ'_natural h (short S.X₁) φ,hφ,CategoryTheory.Functor.map_id]
  exact OrderedCech.Comparison.map_id _

end ANNS.ChapterII.Underlying
