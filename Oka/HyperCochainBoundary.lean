module

public import Oka.HyperCochainCone

/-! The roof from the mapping cone gives the distinguished triangle attached to a short exact sequence of bounded-below complexes. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open CochainComplex.mappingCone
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 144000
universe v u w
variable {C : Type u} [Category.{v} C] [Abelian C]
variable (S : ShortComplex (CochainComplex.Plus C))
variable [HasDerivedCategory.{w} C] (h : (forgetSeq S).ShortExact)

def delta : Plus.Q.obj S.X₃ ⟶ (Plus.Q.obj S.X₁)⟦(1 : ℤ)⟧ :=
  let _ := projection_iso S h
  inv (Plus.Q.map (projection S)) ≫ ShiftedHom.map (connect S) Plus.Q

@[reassoc]
theorem projection_delta :
    Plus.Q.map (projection S) ≫ delta S h = ShiftedHom.map (connect S) Plus.Q := by
  let _ := projection_iso S h
  unfold delta
  rw [IsIso.hom_inv_id_assoc]

theorem delta_ι :
    ShiftedHom.map (delta S h) Plus.ι = triangleOfSESδ h := by
  have := quasiIso_descShortComplex h
  apply (cancel_epi (Q.map (descShortComplex (forgetSeq S)))).mp
  change Plus.ι.map (Plus.Q.map (projection S)) ≫ Plus.ι.map (delta S h) ≫ _ = _
  rw [← CategoryTheory.Functor.map_comp_assoc,projection_delta]
  change ShiftedHom.map (ShiftedHom.map (connect S) Plus.Q) Plus.ι = _
  rw [map_Q_ι,connect_ι]
  exact (descShortComplex_triangleOfSESδ h).symm

theorem distinguished :
    Triangle.mk (Plus.Q.map S.f) (Plus.Q.map S.g) (delta S h) ∈ distTriang _ := by
  apply (Plus.ι.map_distinguished_iff _).mp
  simp only [CategoryTheory.Functor.mapTriangle_obj,Triangle.mk_mor₁,Triangle.mk_mor₂,
    Triangle.mk_mor₃,Triangle.mk_obj₁]
  change Triangle.mk _ _ (ShiftedHom.map (delta S h) Plus.ι) ∈ _
  rw [delta_ι]
  exact triangleOfSES_distinguished h
end Oka.Grauert.Hyper.Exchange
