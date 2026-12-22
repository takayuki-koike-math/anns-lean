module

public import Oka.HyperIntervalExact
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-! The interval objects in the bounded-below derived category and their connecting morphism. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 143000
universe v u w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable (K : CochainComplex.Plus C)
variable {a b c d e f : EInt} {i j k : ℤ}
open DerivedCategory
variable (l : a ≤ b) (r : b ≤ c)

def window (a b : EInt) : CochainComplex.Plus C := by
  refine ⟨interval K.obj a b,?_⟩
  obtain ⟨n,h⟩ := K.property
  refine ⟨n,(CochainComplex.isStrictlyGE_iff _ n).mpr ?_⟩
  intro i g
  by_cases v : active a b i
  · exact ((CochainComplex.isStrictlyGE_iff K.obj n).mp h i g).of_iso (termIso K.obj v)
  · exact off_zero K.obj v

abbrev piece (a b : EInt) := Plus.Q.obj (window K a b)

def step (p : a ≤ c) (q : b ≤ d) : piece K a b ⟶ piece K c d :=
  Plus.Q.map (ObjectProperty.homMk (move K.obj p q))

@[simp]
theorem step_id (a b : EInt) :
    step K (a := a) (b := b) le_rfl le_rfl = 𝟙 (piece K a b) := by
  apply Plus.ι.map_injective
  change Q.map (move K.obj (a := a) (b := b) le_rfl le_rfl) = 𝟙 _
  rw [move_id,Q.map_id]

@[reassoc]
theorem step_comp (l : a ≤ c) (r : b ≤ d) (p : c ≤ e) (q : d ≤ f) :
    step K l r ≫ step K p q = step K (l.trans p) (r.trans q) := by
  apply Plus.ι.map_injective
  rw [Functor.map_comp]
  change Q.map (move K.obj l r) ≫ Q.map (move K.obj p q) = Q.map (move K.obj (l.trans p) (r.trans q))
  rw [← Functor.map_comp,move_comp]

def connecting : Plus.ι.obj (piece K b c) ⟶ (Plus.ι.obj (piece K a b))⟦(1 : ℤ)⟧ :=
  triangleOfSESδ (cut_exact K.obj l r)

def delta : piece K b c ⟶ (piece K a b)⟦(1 : ℤ)⟧ :=
  Plus.ι.preimage (connecting K l r ≫
    (Plus.ι.commShiftIso (1 : ℤ)).inv.app (piece K a b))

theorem delta_image : Plus.ι.map (delta K l r) ≫
    (Plus.ι.commShiftIso (1 : ℤ)).hom.app (piece K a b) =
      connecting K l r := by
  unfold delta
  rw [Functor.map_preimage,assoc,Iso.inv_hom_id_app]
  exact Category.comp_id _

theorem distinguished :
    Triangle.mk (step K (a := a) le_rfl r) (step K l (b := c) le_rfl)
      (delta K l r) ∈ distTriang _ := by
  apply (Plus.ι.map_distinguished_iff _).mp
  simp only [Functor.mapTriangle_obj,Triangle.mk_mor₁,Triangle.mk_mor₂,
    Triangle.mk_mor₃,Triangle.mk_obj₁]
  rw [delta_image]
  exact triangleOfSES_distinguished (cut_exact K.obj l r)
end Oka.Grauert.Hyper.Terms
