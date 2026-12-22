module

public import Oka.HyperShiftedCohomology
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-! Representing the boundary morphism by two maps from the mapping cone inside the bounded-below category of complexes. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open CochainComplex.mappingCone
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 129000
universe v u w
variable {C : Type u} [Category.{v} C] [Abelian C]
variable (S : ShortComplex (CochainComplex.Plus C))

abbrev forgetSeq := S.map (CochainComplex.Plus.ι C)

def cone : CochainComplex.Plus C := by
  refine ⟨CochainComplex.mappingCone (forgetSeq S).f,?_⟩
  obtain ⟨a,p⟩ := S.X₁.property
  obtain ⟨b,q⟩ := S.X₂.property
  exact ⟨min (a-1) b,CochainComplex.isStrictlyGE_mappingCone S.f.hom a b _⟩

def projection : cone S ⟶ S.X₃ :=
  ObjectProperty.homMk (descShortComplex (forgetSeq S))

def connect : cone S ⟶ S.X₁⟦(1 : ℤ)⟧ :=
  (CochainComplex.Plus.ι C).preimage
    ((triangle (forgetSeq S).f).mor₃ ≫
      ((CochainComplex.Plus.ι C).commShiftIso (1 : ℤ)).inv.app S.X₁)

theorem connect_ι :
    ShiftedHom.map (connect S) (CochainComplex.Plus.ι C) =
      (triangle (forgetSeq S).f).mor₃ := by
  unfold connect ShiftedHom.map
  erw [CategoryTheory.Functor.map_preimage,assoc,Iso.inv_hom_id_app]
  exact comp_id _

variable [HasDerivedCategory.{w} C]
theorem projection_iso (h : (forgetSeq S).ShortExact) :
    IsIso (Plus.Q.map (projection S)) := by
  have := quasiIso_descShortComplex h
  have : IsIso (Plus.ι.map (Plus.Q.map (projection S))) :=
    inferInstanceAs (IsIso (Q.map (descShortComplex (forgetSeq S))))
  exact isIso_of_fully_faithful Plus.ι _
end Oka.Grauert.Hyper.Exchange
