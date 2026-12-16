module

public import ANNS.ChapterII.UnderlyingGlobal
public import ANNS.ChapterII.AcyclicResolution

/-! # ANNS II.3.66. The exact augmented complex after forgetting scalars. -/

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


/-- The three exactness conditions and the positive Ext vanishing in abelian sheaves. -/
structure Resolution (K : CochainComplex (AbSheaf X) ℕ) (a : F ⟶ K.X 0) : Prop where
  mono : Mono a
  first : ExactPair a (K.d 0 1)
  exact : ∀ n : ℕ, K.ExactAt (n+1)
  acyclic : ∀ i q : ℕ, Subsingleton (Hs (K.X i) (q+1))

variable {K : CochainComplex (SheafOfModules.{u} R) ℕ} {a : M ⟶ K.X 0}

abbrev additiveComplex (K : CochainComplex (SheafOfModules.{u} R) ℕ) :=
  ((forgetAb R).mapHomologicalComplex _).obj K

theorem resolution (h : IsAcyclicResolution (SheafOfModules.evaluation R (op ⊤)) K a) :
    Resolution (additiveComplex K) ((forgetAb R).map a) := by
  have := h.mono
  refine ⟨inferInstance,?_,fun n ↦ ShortComplex.Exact.map (h.exact n) (toTopSheaf R),
    fun i ↦ acyclic _ (h.acyclic i)⟩
  obtain ⟨hz,he⟩ := h.first
  exact ⟨by change (forgetAb R).map a ≫ (forgetAb R).map _ = 0
            rw [← CategoryTheory.Functor.map_comp,hz,CategoryTheory.Functor.map_zero],
    he.map (toTopSheaf R)⟩

end ANNS.ChapterII.Underlying
