module

public import Oka.AdicEstimate
public import Oka.TowerThreshold

/-! Finite-level comparison for an arbitrary list of generators and exact meaning of the two estimates. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Adic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter ComplexStalk
variable {l m r : List (Coeff S ⊤)}
variable {z w t : Coeff S ⊤}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)


abbrev residue (D : Thickening S B) (c : ℂ →+* Coeff S ⊤) (p : Y)
    (L : SheafOfModules.{0} S) (l : List (Coeff S ⊤)) := G c L p ⧸ multiples D c p L l

def drop (D : Thickening S B) (c : ℂ →+* Coeff S ⊤) (p : Y)
    (L : SheafOfModules.{0} S) (h : Refines l m) :
    residue D c p L l →ₗ[ℂ] residue D c p L m :=
  Submodule.mapQ _ _ LinearMap.id (multiples_le D c p L h)

def compare (l : List (Coeff S ⊤)) :
    residue D c p (Parameter.image u M q) l →ₗ[ℂ] E u q c p (Q u M l) :=
  Submodule.liftQ _ _ (all_multiples u M c p l q)

theorem compare_mk (l : List (Coeff S ⊤)) (x : E u q c p M) :
    compare u M q c p l (Submodule.Quotient.mk x) = toCut u q c p M l x := rfl

theorem compare_range (l : List (Coeff S ⊤)) :
    (compare u M q c p l).range = (toCut u q c p M l).range := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨y,rfl⟩
  · rintro ⟨y,rfl⟩
    exact ⟨Submodule.Quotient.mk y,rfl⟩

theorem compatible (h : Refines l m) (x : residue D c p (Parameter.image u M q) l) :
    step u q c p M h (compare u M q c p l x) =
      compare u M q c p m (drop D c p (Parameter.image u M q) h x) := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact step_toCut u q c p h x

theorem drop_equal (e : Estimate u M c p l m)
    (x y : residue D c p (Parameter.image u M q) l)
    (h : compare u M q c p l x = compare u M q c p l y) :
    drop D c p (Parameter.image u M q) e.refines x =
      drop D c p (Parameter.image u M q) e.refines y := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [compare_mk,compare_mk] at h
  exact Submodule.Quotient.eq _ |>.mpr (e.kernel q (x-y) (by rw [map_sub,h,sub_self]))

theorem step_range (e : Estimate u M c p l m) :
    (step u q c p M e.refines).range = (compare u M q c p m).range := by
  rw [compare_range]
  refine le_antisymm (e.lift q) ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨_,step_toCut u q c p e.refines x⟩

end Oka.Grauert.Adic
