module

public import Oka.HyperConvergence

/-! Transport all pages and the full convergence filtration under an exact functor. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable {E : E₂CohomologicalSpectralSequence C} {a n : ℤ} {A : C}

def mappedPages (E : E₂CohomologicalSpectralSequence C) :
    E₂CohomologicalSpectralSequence D where
  page r hr := (F.mapHomologicalComplex _).obj (E.page r hr)
  iso r s x v hr :=
    (((E.page r hr).sc x).mapHomologyIso F) ≪≫ F.mapIso (E.iso r s x v hr)

def Convergence.mapExact (c : Convergence E a n A) :
    Convergence (mappedPages F E) a n (F.obj A) where
  obj q := F.obj (c.obj q)
  emb q := F.map (c.emb q)
  mono q := by let _ := c.mono q; infer_instance
  next q := F.map (c.next q)
  fac q := by rw [← F.map_comp,c.fac]
  zero q h := F.map_isZero (c.zero q h)
  full q h := by let _ := c.full q h; infer_instance
  gr q := F.obj (c.gr q)
  out q := F.map (c.out q)
  comp q := by rw [← F.map_comp,c.comp,F.map_zero]
  exact q := (c.exact q).map_of_exact F
  stable r q hr l u := F.mapIso (c.stable r q hr l u)
end Oka.Grauert.Hyper
