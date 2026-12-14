module

public import ANNS.ChapterI.IntegralSimplicialOpenPresheaf
public import ANNS.ChapterI.IntegralLinearOpenComplexLocalComparison

/-! # Actual simplicial restriction as a morphism of open cochain complexes -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function CategoryTheory TopologicalSpace
open scoped Simplicial

namespace ANNS.Integral.SimplicialOpen
open ANNS.Integral.SimplicialCochains

universe u w
variable (F : Type w) [AddCommGroup F]
variable {M : Type u} [TopologicalSpace M] {X Y : SSet.{u}}
    (zX : X ⟶ SmallSingular.singular M) (zY : Y ⟶ SmallSingular.singular M)
    (f : X ⟶ Y) (hf : zX=f ≫ zY)

def localizedMap (W : Opens M) : (localized zX W : SSet) ⟶ (localized zY W : SSet) where
  app a := TypeCat.ofHom (fun s ↦ ⟨f.app a s.val,by
    apply (mem_localized_iff zY W a _).mpr
    have he : zX.app a s.val=zY.app a (f.app a s.val) :=
      congrArg (fun k : X ⟶ SmallSingular.singular M ↦ k.app a s.val) hf
    intro x
    exact Eq.mp (congrArg (fun σ : (SmallSingular.singular M).obj a ↦ σ.down.hom x ∈ W) he)
      ((mem_localized_iff zX W a s.val).mp s.property x)⟩)
  naturality _ _ g := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    exact congrArg (fun k ↦ k s.val) (f.naturality g)

def comparison (q : ℕ) : LinearOpenPresheaf.Hom (presheaf F zY q) (presheaf F zX q) where
  component W := pullback F (localizedMap zX zY f hf W) q
  natural _ _ _ _ := by funext s; rfl

theorem comparison_d (q : ℕ) (W : Opens M) (x : (presheaf F zY q).obj W) :
    (comparison F zX zY f hf (q+1)).component W ((differential F zY q).component W x)=
      (differential F zX q).component W ((comparison F zX zY f hf q).component W x) :=
  pullback_differential F (localizedMap zX zY f hf W) q x

theorem localMap_eq (W : Opens M) (q : ℕ) :
    LinearOpenComplex.localMap (presheaf F zY) (differential F zY) (differential_square F zY)
      (presheaf F zX) (differential F zX) (differential_square F zX)
      (comparison F zX zY f hf) (comparison_d F zX zY f hf) W q=
        cohomologyPullback F (localizedMap zX zY f hf W) q := rfl

end ANNS.Integral.SimplicialOpen
