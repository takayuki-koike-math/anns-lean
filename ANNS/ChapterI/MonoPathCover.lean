module

public import ANNS.ChapterI.MonoDeck

/-! # Deck transformations act by prepending loops to based paths
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function Set Topology Bundle
open scoped Classical
universe u v w

namespace ANNS.CousinData.Flat.PathAtlas

open AlgebraicTopology Path.Homotopic.Quotient
variable {X ι : Type*} [TopologicalSpace X] {b : X} (T : PathAtlas b ι)
  [LocallyPathConnectedSpace X]

open CoveringNaturality

theorem translate_coord (g : Pi1 X b) (z : ↥(T.project ⁻¹' {b})) :
    T.coord ⟨T.translate g z,z.property⟩ = T.coord z * identityRep b (MulOpposite.op g) := by
  rcases z with ⟨⟨x,a⟩,hx⟩
  change x = b at hx
  subst x
  change T.universalDatum.transition (T.index b) (T.index b) b *
    ((show Deck b from a) * identityRep b (MulOpposite.op g)) =
    T.universalDatum.transition (T.index b) (T.index b) b * (show Deck b from a) *
      identityRep b (MulOpposite.op g)
  rw [mul_assoc]

theorem translate_origin (g : Pi1 X b) :
    T.covering.monodromy g.unop.asHom T.origin =
      (⟨T.translate g T.origin,T.origin.property⟩ : ↥(T.project ⁻¹' {b})) := by
  apply T.coord.injective
  rw [T.based_transport,T.translate_coord,show T.coord T.origin = 1 from T.coord.apply_symm_apply _,
    mul_one,one_mul]
  rfl

variable [PathConnectedSpace X]

def pathModel (x : X) : Paths b x ≃ ↥(T.project ⁻¹' {x}) :=
  Equiv.ofBijective _ (all_endpoints T.covering T.origin T.monodromy_bijective x)

theorem deck_path {x : X} (g : Pi1 X b) (a : Paths b x) :
    T.deck g (T.pathModel x a) = (T.pathModel x (g.unop.asHom.trans a)).val := by
  let f : C(T.Cover,T.Cover) := ⟨T.translate g,T.translate_continuous g⟩
  have hf : T.project ∘ f = T.project := rfl
  change T.translate g (T.covering.monodromy a T.origin) =
    (T.covering.monodromy (g.unop.asHom.trans a) T.origin).val
  rw [T.covering.monodromy_trans_apply,T.translate_origin]
  exact congrArg Subtype.val
    (monodromy_natural T.covering T.covering f hf a T.origin).symm

end ANNS.CousinData.Flat.PathAtlas
