module

public import Oka.HyperFiltrationEdges

/-! A short exact row with all three terms specified, and its transport by isomorphisms. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows Oka.Grauert.Hyper
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 107000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable {U V W U' V' W' : D}

structure ShortRow (U V W : D) where
  f : U ⟶ V
  g : V ⟶ W
  zero : f ≫ g = 0
  exact : (ShortComplex.mk _ _ zero).ShortExact

namespace ShortRow

abbrev complex (s : ShortRow U V W) : ShortComplex D :=
  ShortComplex.mk _ _ s.zero

def ofExact (T : ShortComplex D) (e : T.ShortExact) : ShortRow T.X₁ T.X₂ T.X₃ :=
  ⟨T.f,T.g,T.zero,e⟩

def transport (s : ShortRow U V W) (a : U ≅ U') (b : V ≅ V') (c : W ≅ W') :
    ShortRow U' V' W' where
  f := a.inv ≫ s.f ≫ b.hom
  g := b.inv ≫ s.g ≫ c.hom
  zero := by rw [assoc,assoc,b.hom_inv_id_assoc,← assoc s.f,s.zero,zero_comp,comp_zero]
  exact := by
    refine ShortComplex.shortExact_of_iso (S₁ := s.complex) ?_ s.exact
    exact ShortComplex.isoMk a b c (by simp [complex]) (by simp [complex])

def leftIso (s : ShortRow U V W) (h : IsZero W) : U ≅ V :=
  let _ : IsIso s.f := s.exact.isIso_f_iff.mpr h
  asIso s.f

def rightIso (s : ShortRow U V W) (h : IsZero U) : V ≅ W :=
  let _ : IsIso s.g := s.exact.isIso_g_iff.mpr h
  asIso s.g
end ShortRow
end Oka.Grauert.Hyper
