module

public import Oka.HyperCochainBoundary

/-! Naturality of the connecting morphism for arbitrary morphisms between short exact sequences of bounded below complexes. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
universe v u w
variable {C : Type u} [Category.{v} C] [Abelian C]
open DerivedCategory
variable [HasDerivedCategory.{w} C]
variable {S T : ShortComplex (CochainComplex.Plus C)}
variable (s : (forgetSeq S).ShortExact) (t : (forgetSeq T).ShortExact)

@[reassoc]
theorem delta_natural (u : S ⟶ T) :
    delta S s ≫ (Plus.Q.map u.τ₁)⟦(1 : ℤ)⟧' = Plus.Q.map u.τ₃ ≫ delta T t := by
  apply Plus.ι.map_injective
  rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]
  apply (cancel_mono ((Plus.ι.commShiftIso (1 : ℤ)).hom.app (Plus.Q.obj T.X₁))).mp
  have e := (Plus.ι.commShiftIso (1 : ℤ)).hom.naturality (Plus.Q.map u.τ₁)
  simp only [CategoryTheory.Functor.comp_map] at e
  rw [assoc,assoc,e,← assoc]
  change ShiftedHom.map (delta S s) Plus.ι ≫ _ =
    _ ≫ ShiftedHom.map (delta T t) Plus.ι
  rw [delta_ι,delta_ι]
  exact triangleOfSESδ_naturality s t ((CochainComplex.Plus.ι C).mapShortComplex.map u)
end Oka.Grauert.Hyper.Exchange
