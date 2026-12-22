module

public import ANNS.ChapterIII.SeparationResolution
public import ANNS.ChapterIII.BranchCodimension

/-! # ANNS III.2.71–72. Local irreducible components do not depend on the open chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2030000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Depth

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

open Branches Reduction
variable {A B : Finset ι} {i j : ι} {W : Set R.space}

open Separation
variable {P Q : SetGerm R x} {c : T ⟶ R} {b : S ⟶ R}

def branches (R : LocRingSpC) (x : R.space) (P : SetGerm R x) : Set (SetGerm R x) :=
  {Q | Component R x P Q}

def count (R : LocRingSpC) (x : R.space) : ℕ := (branches R x ⊤).ncard

theorem finite (h : IsComplexSpace R) (x : R.space) : (branches R x ⊤).Finite :=
  finite_components h (analytic_top h x)

theorem positive (h : IsComplexSpace R) (x : R.space) : 0 < count R x := by
  obtain ⟨Q,hQ,_⟩ := (Dimension.component_max h x).1
  exact (ncard_pos (finite h x)).mpr ⟨Q,hQ⟩

variable (c : T ⟶ R) [hc : LocallyRingedSpace.IsOpenImmersion c.val]
    (y : T.space) (E F : Set R.space)

theorem irreducible_open (h : IsComplexSpace R) (k : IsComplexSpace T) :
    Branches.Irreducible R (c.val.base y) (setGerm R (c.val.base y) E) ↔
    Branches.Irreducible T y (setGerm T y (c.val.base ⁻¹' E)) := by
  refine ⟨open_irreducible c y E k h,fun a => ?_⟩
  exact of_prime h (ANNS.ChapterIII.GradientGraph.analytic_of_open h k c a.1)
    ((prime_equiv (openRing c y E)).mpr (a.prime k))

theorem component_open (h : IsComplexSpace R) (k : IsComplexSpace T) :
    Component R (c.val.base y) (setGerm R (c.val.base y) E) (setGerm R (c.val.base y) F) ↔
    Component T y (setGerm T y (c.val.base ⁻¹' E)) (setGerm T y (c.val.base ⁻¹' F)) := by
  constructor
  · intro a
    refine ⟨(irreducible_open c y F h k).mp a.1,(open_le c y F E).mp a.2.1,?_⟩
    intro Z
    obtain ⟨B,rfl⟩ := Branches.representative Z
    have er : c.val.base ⁻¹' (c.val.base '' B) = B :=
      preimage_image_eq B hc.base_open.injective
    rw [← er]
    intro hi hl he
    exact (open_le c y _ F).mp (a.2.2 _ ((irreducible_open c y _ h k).mpr hi)
      ((open_le c y _ E).mpr hl) ((open_le c y F _).mpr he))
  intro a
  refine ⟨(irreducible_open c y F h k).mpr a.1,(open_le c y F E).mpr a.2.1,?_⟩
  intro Z hi hl he
  obtain ⟨B,rfl⟩ := Branches.representative Z
  exact (open_le c y B F).mpr (a.2.2 _ ((irreducible_open c y _ h k).mp hi)
    ((open_le c y _ E).mp hl) ((open_le c y F _).mp he))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Depth
