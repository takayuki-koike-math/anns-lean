module

public import ANNS.ChapterI.MVUnion

/-! # Gluing maps out of simplicial chains on a union
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Simplicial Classical
universe u v w

namespace ANNS.MayerVietoris

variable {C : Type v} [Category.{w} C] [Abelian C] [HasCoproducts.{u} C]
  {X : SSet.{u}} (R : C) (A B : X.Subcomplex)

variable (s : PushoutCocone (fstIn R A B) (sndIn R A B))

def atSimplex (n : ℕ) (σ : ((A ⊔ B : X.Subcomplex) : SSet) _⦋n⦌) : R ⟶ s.pt.X n :=
  if h : σ.val ∈ A.obj _ then
    (A : SSet).ιChainComplex ⟨σ.val,h⟩ ≫ s.inl.f n
  else
    (B : SSet).ιChainComplex ⟨σ.val,Or.resolve_left σ.property h⟩ ≫ s.inr.f n

def glueAt (n : ℕ) : (chains R (A ⊔ B)).X n ⟶ s.pt.X n :=
  Sigma.desc (atSimplex R A B s n)

theorem glue_at (n : ℕ) (σ : ((A ⊔ B : X.Subcomplex) : SSet) _⦋n⦌) :
    ((A ⊔ B : X.Subcomplex) : SSet).ιChainComplex σ ≫ glueAt R A B s n =
      atSimplex R A B s n σ := by
  simp [glueAt,SSet.ιChainComplex]

theorem glue_left (n : ℕ) :
    (fstOut R A B).f n ≫ glueAt R A B s n = s.inl.f n := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc,fstOut,inj_incl,glue_at,atSimplex,dite_eq_left σ.property]
  rfl

theorem glue_right (n : ℕ) :
    (sndOut R A B).f n ≫ glueAt R A B s n = s.inr.f n := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc,sndOut,inj_incl,glue_at,atSimplex]
  split
  next h =>
    let t : ((A ⊓ B : X.Subcomplex) : SSet) _⦋n⦌ := ⟨σ.val,h,σ.property⟩
    have he := congrArg (fun k : chains R (A ⊓ B) ⟶ s.pt ↦
      ((A ⊓ B : X.Subcomplex) : SSet).ιChainComplex t ≫ k.f n) s.condition
    simp only [comp_f,← Category.assoc,fstIn,sndIn,inj_incl] at he
    exact he
  next => rfl

def glue : chains R (A ⊔ B) ⟶ s.pt where
  f := glueAt R A B s
  comm' i j _ := by
    apply legs_ext
    · rw [← Category.assoc,glue_left,← Category.assoc,(fstOut R A B).comm,
        Category.assoc,glue_left,s.inl.comm]
    · rw [← Category.assoc,glue_right,← Category.assoc,(sndOut R A B).comm,
        Category.assoc,glue_right,s.inr.comm]

theorem union_pushout : IsPushout (fstIn R A B) (sndIn R A B)
    (fstOut R A B) (sndOut R A B) := by
  refine ⟨⟨square R A B⟩,⟨PushoutCocone.IsColimit.mk (square R A B) (glue R A B) ?_ ?_ ?_⟩⟩
  · intro t
    ext n : 1
    exact glue_left R A B t n
  · intro t
    ext n : 1
    exact glue_right R A B t n
  · intro t m hl hr
    ext n : 1
    apply legs_ext
    · rw [← comp_f,hl]
      exact (glue_left R A B t n).symm
    · rw [← comp_f,hr]
      exact (glue_right R A B t n).symm

end ANNS.MayerVietoris
