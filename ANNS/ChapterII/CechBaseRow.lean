module

public import ANNS.ChapterII.CechBaseComparison

/-! # ANNS II.3.79–81. Extend any coefficient map over a short exact sequence with injective middle target. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.BaseMap

universe u

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext enough
variable {X Y Z : TopCat.{u}} {ι κ τ : Type u}
    {U : ι → Opens X} {V : κ → Opens X} {n m : ℕ}
    {F F' : AbSheaf X} {G G' : AbSheaf Y} {B : AbSheaf Z}

attribute [local instance] left right additive

variable (f : Y ⟶ X)

theorem row_extension {T : ShortComplex (AbSheaf X)} {R : ShortComplex (AbSheaf Y)}
    (hT : T.ShortExact) [Injective R.X₂] (a : T.X₁ ⟶ (push f).obj R.X₁) :
    ∃ (b : T.X₂ ⟶ (push f).obj R.X₂) (c : T.X₃ ⟶ (push f).obj R.X₃),
      T.f ≫ b = a ≫ (push f).map R.f ∧ T.g ≫ c = b ≫ (push f).map R.g := by
  obtain ⟨e,he⟩ := Comparison.extend (hT.map_of_exact (inv f)) R (adjoint f a)
  refine ⟨(adj f).homEquiv _ _ e.τ₂,(adj f).homEquiv _ _ e.τ₃,?_,?_⟩
  · have hk : (adj f).homEquiv T.X₁ R.X₁ e.τ₁ = a :=
      (congrArg ((adj f).homEquiv _ _) he).trans (Equiv.apply_symm_apply _ _)
    have hb := congrArg ((adj f).homEquiv T.X₁ R.X₂) e.comm₁₂
    exact ((adj f).homEquiv_naturality_left T.f e.τ₂).symm.trans
      (hb.symm.trans (((adj f).homEquiv_naturality_right e.τ₁ R.f).trans
        (congrArg (· ≫ (push f).map R.f) hk)))
  · exact ((adj f).homEquiv_naturality_left T.g e.τ₃).symm.trans
      ((congrArg ((adj f).homEquiv _ _) e.comm₂₃.symm).trans
       ((adj f).homEquiv_naturality_right e.τ₂ R.g))

theorem row_delta (a : F ⟶ (push f).obj G) :
    ∃ c : (row F).X₃ ⟶ (push f).obj (row G).X₃,
      ∀ (n : ℕ) (x : Hs (row F).X₃ n),
        pullSheaf f a (n+1) (connectingS (seq F) n x) =
          connectingS (seq G) n (pullSheaf f c n x) := by
  obtain ⟨b,c,hb,hc⟩ := row_extension f (R := row G) (seq F) a
  exact ⟨c,fun _ x ↦ pullSheaf_delta f (seq F) (seq G) a b c hb hc x⟩

theorem compose_square {B' : AbSheaf Z} (g : Z ⟶ Y)
    (a : F ⟶ (push f).obj G) (a' : F' ⟶ (push f).obj G')
    (b : G ⟶ (push g).obj B) (b' : G' ⟶ (push g).obj B')
    {k : F ⟶ F'} {l : G ⟶ G'} {r : B ⟶ B'}
    (ha : k ≫ a' = a ≫ (push f).map l) (hb : l ≫ b' = b ≫ (push g).map r) :
    k ≫ compose f a' g b' = compose f a g b ≫ (push (g ≫ f)).map r := by
  unfold compose
  rw [← Category.assoc,ha,Category.assoc,← Functor.map_comp,hb,Functor.map_comp,
    ← Category.assoc]
  rfl

end ANNS.ChapterII.OrderedCech.Comparison.BaseMap
