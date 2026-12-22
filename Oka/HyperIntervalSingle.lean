module

public import Oka.HyperIntervalComplex

/-! Singleton windows are canonically isomorphic to a single cochain complex, before localization. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 123000
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable (K : CochainComplex C ℤ)
variable {a b c d e f : EInt} {i j k : ℤ}

def singletonBand (a b : EInt) (i : ℤ) : Prop := ∀ j, active a b j ↔ j = i

theorem one_band (p l : ℤ) :
    singletonBand ((-p-l : ℤ) : EInt) ((-p-l+1 : ℤ) : EInt) (p+l) := by
  intro j
  simp [active]
  omega

variable (h : singletonBand a b i)

include h in
theorem one_zero (v : j ≠ i) : IsZero ((interval K a b).X j) :=
  off_zero K (fun e => v ((h j).mp e))

def component (n : ℤ) :
    (interval K a b).X n ≅ ((single C (.up ℤ) i).obj (K.X i)).X n :=
  if e : n = i then by
    subst n
    exact termIso K ((h i).mpr rfl) ≪≫ (singleObjXSelf _ _ _).symm
  else (one_zero K h e).iso (isZero_single_obj_X _ _ _ _ e)

def oneIso : interval K a b ≅ (single C (.up ℤ) i).obj (K.X i) :=
  Hom.isoOfComponents (component K h) (by
    intro m n v
    change m + 1 = n at v
    by_cases e : m = i
    · exact (isZero_single_obj_X _ _ _ n (show n ≠ i by omega)).eq_of_tgt _ _
    · exact (one_zero K h e).eq_of_src _ _)

theorem oneIso_f :
    (oneIso K h).hom.f i = into K a b i ≫ (singleObjXSelf (.up ℤ) i (K.X i)).inv := by
  simp only [oneIso,Hom.isoOfComponents_hom_f,component]
  rfl
end Oka.Grauert.Hyper.Terms
