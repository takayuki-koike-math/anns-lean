module

public import ANNS.ChapterII.CechConnectingMap

/-! # ANNS II.3.80. Change of lifts and refinement compatibility of the connecting morphism -/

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

open HomologicalComplex

set_option maxHeartbeats 900000

theorem lifting_difference (D : ShortComplex (CochainComplex (ModuleCat.{u} ℤ) ℕ))
    (hD : D.ShortExact) (i : ℕ) (b b' : D.X₂.X i) (hb : D.g.f i b = D.g.f i b')
    (a a' : D.X₁.X (i+1)) (ha : D.f.f (i+1) a = D.X₂.d i (i+1) b)
    (ha' : D.f.f (i+1) a' = D.X₂.d i (i+1) b') :
    ∃ t : D.X₁.X i, D.f.f i t = b - b' ∧ D.X₁.d i (i+1) t = a - a' := by
  have e := (shortExact_iff_degreewise_shortExact D).mp hD
  have he : D.g.f i (b-b') = 0 := by rw [map_sub,hb,sub_self]
  obtain ⟨t,ht⟩ := (ShortComplex.moduleCat_exact_iff _).mp (e i).exact _ he
  change D.f.f i t = b-b' at ht
  refine ⟨t,ht,?_⟩
  apply (ModuleCat.mono_iff_injective (D.f.f (i+1))).mp (e (i+1)).mono_f
  rw [← ConcreteCategory.comp_apply,← D.f.comm,ConcreteCategory.comp_apply,
    ht,map_sub,map_sub,ha,ha']

variable {T : ShortComplex (AbSheaf X)} (h : T.ShortExact) (hl : Leray T.X₁ U)

include h hl in
theorem change_lift (n : ℕ) (b b' : C T.X₂.obj U n)
    (hb : (coeffMap U T.g).f n b = (coeffMap U T.g).f n b')
    (a a' : C T.X₁.obj U (n+1))
    (ha : (coeffMap U T.f).f (n+1) a = coboundary T.X₂.obj U n b)
    (ha' : (coeffMap U T.f).f (n+1) a' = coboundary T.X₂.obj U n b') :
    ∃ t : C T.X₁.obj U n, (coeffMap U T.f).f n t = b - b' ∧
      coboundary T.X₁.obj U n t = a - a' := by
  rw [coboundary_eq] at ha ha' ⊢
  exact lifting_difference _ (coeff_short_exact U T h hl) n b b' hb a a' ha ha'

theorem coeff_refine {F G : AbSheaf X} (f : F ⟶ G) (r : Refinement U V) :
    coeffMap U f ≫ chainMap G.obj r = chainMap F.obj r ≫ coeffMap V f := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  funext t
  exact (ConcreteCategory.congr_hom (f.hom.naturality (homOfLE (refine_le r t)).op)
    (c (r.index ∘ t))).symm

def coeffRefinement (T : ShortComplex (AbSheaf X)) (r : Refinement U V) :
    coeffSequence U T ⟶ coeffSequence V T :=
  ShortComplex.homMk (chainMap T.X₁.obj r) (chainMap T.X₂.obj r) (chainMap T.X₃.obj r)
    (coeff_refine T.f r).symm (coeff_refine T.g r).symm

theorem connecting_refine (r : Refinement U V) (hv : Leray T.X₁ V) (n : ℕ) :
    connecting h hl n ≫ onH T.X₁.obj r (n+1) =
      onH T.X₃.obj r n ≫ connecting h hv n :=
  HomologySequence.δ_naturality (coeffRefinement T r) (coeff_short_exact U T h hl)
    (coeff_short_exact V T h hv) n (n+1) rfl

end OrderedCech

end ANNS.ChapterII
