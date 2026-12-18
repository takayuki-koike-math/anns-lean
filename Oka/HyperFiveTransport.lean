module

public import Oka.HyperFiveSequence

/-! Transport a five-term exact sequence along isomorphisms at its five objects. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows Oka.Grauert.Hyper
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 131000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable {U A V W B : D}
variable {U' A' V' W' B' : D} {d : V ⟶ W} (c : FiveTerms U A V W B d)

def FiveTerms.transport (i : U ≅ U') (a : A ≅ A') (v : V ≅ V') (w : W ≅ W')
    (b : B ≅ B') : FiveTerms U' A' V' W' B' (v.inv ≫ d ≫ w.hom) where
  first := i.inv ≫ c.first ≫ a.hom
  second := a.inv ≫ c.second ≫ v.hom
  fourth := w.inv ≫ c.fourth ≫ b.hom
  mono := by let _ := c.mono; infer_instance
  exact := by
    apply exact_four
    · exact transport_pair _ (c.exact.exact 0) i.inv a.symm v.hom
    · exact transport_pair _ (c.exact.exact 1) a.inv v.symm w.hom
    · exact transport_pair _ (c.exact.exact 2) v.inv w.symm b.hom

def FiveTerms.left : ShortComplex D := c.exact.sc 0

def FiveTerms.middle : ShortComplex D := c.exact.sc 1

def FiveTerms.right : ShortComplex D := c.exact.sc 2

theorem FiveTerms.left_exact : c.left.Exact := c.exact.exact 0

theorem FiveTerms.middle_exact : c.middle.Exact := c.exact.exact 1

theorem FiveTerms.right_exact : c.right.Exact := c.exact.exact 2

theorem FiveTerms.short (h : d = 0) : c.left.ShortExact :=
  ShortComplex.ShortExact.mk' c.left_exact c.mono
    ((c.middle.exact_iff_epi h).mp c.middle_exact)
end Oka.Grauert.Hyper
