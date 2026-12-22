module

public import ANNS.ChapterIII.NaturalArcs

/-! # ANNS III.2.71–72. Reduced curves with two branches of arbitrary positive order of contact -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 930000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets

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
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open Reduction Monomial.Separation SurfaceDescent.Curve
variable {A B C K : Set R.space} {W Y : Set T.space} {P : Set S.space}
variable {f : S ⟶ R} {g : L ⟶ S} {q : S.space} {o : L.space}
open Branches
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {a : E}
variable {F G : H 2 → ℂ} {φ : ℂ → ℂ} {z : H 3} {p : H 2} {t : ℂ}

variable {c : ℂ} {ψ : ℂ → ℂ} {D : Set (surface φ).space} {b : S ⟶ surface φ}

variable {O : Opens ℂ} {j : ℕ} {w : ℂ} {r₀ : ℂ → ℂ}

/-- The ambient open set only restricts the first coordinate. -/
def band (O : Opens ℂ) : Opens (H 2) :=
  ⟨(fun p => p 0) ⁻¹' (O : Set ℂ),O.isOpen.preimage (continuous_apply 0)⟩

def shape (O : Opens ℂ) (c : ℂ) (j : ℕ) : Set (band O) :=
  {p | (p.val 1)^2 = ((p.val 0 - c)^(j+1))^2}

abbrev testSpace (O : Opens ℂ) (c : ℂ) (j : ℕ) :=
  subspace (model (band O)) (shape O c j)

abbrev up (O : Opens ℂ) (c : ℂ) (j : ℕ) := emb (model (band O)) (shape O c j)

def coords (z : (testSpace O c j).space) : H 2 :=
  ((up O c j).val.base z).val

theorem coords_inj : Function.Injective (coords (O := O) (c := c) (j := j)) :=
  fun _ _ e => Subtype.ext (Subtype.ext e)

theorem first_mem (z : (testSpace O c j).space) : coords z 0 ∈ O :=
  ((up O c j).val.base z).property

theorem shape_analytic (O : Opens ℂ) (c : ℂ) (j : ℕ) :
    AnalyticSubset (model (band O)) (shape O c j) := by
  apply analytic_all.mpr
  intro x
  let g := fun p : H 2 => (p 1)^2 - ((p 0 - c)^(j+1))^2
  refine of_good_single (L := domain (band O)) (g := fun z => g z.val) ?_
    (Eventually.of_forall fun _ => sub_eq_zero.symm)
  apply (domain_iff (u := g) (fun _ => rfl)).mpr
  exact ((projection 1 _).pow 2).sub
    ((((projection 0 _).sub analyticAt_const).pow _).pow 2)

theorem test_complex (O : Opens ℂ) (c : ℂ) (j : ℕ) : IsComplexSpace (testSpace O c j) :=
  (canonical (example_2_31_i (example_2_3_domain _)) (shape_analytic O c j)).2.1

theorem test_reduced (O : Opens ℂ) (c : ℂ) (j : ℕ) : Reduced (testSpace O c j) :=
  (canonical (example_2_31_i (example_2_3_domain _)) (shape_analytic O c j)).2.2.1

theorem side (z : (testSpace O c j).space) :
    coords z 1 = (coords z 0 - c)^(j+1) ∨ coords z 1 = - (coords z 0 - c)^(j+1) :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (member (shape_analytic O c j) z)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets
