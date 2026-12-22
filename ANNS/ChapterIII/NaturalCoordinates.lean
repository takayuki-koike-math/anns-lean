module

public import ANNS.ChapterIII.NaturalUnion

/-! # ANNS III.2.71–72. Affine coordinates for the two-sheeted surface -/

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

def pair (x y : ℂ) : H 2 := ![x,y]

def triple (x y z : ℂ) : H 3 := ![x,y,z]

@[simp] theorem pair₀ (x y : ℂ) : pair x y 0 = x := rfl
@[simp] theorem pair₁ (x y : ℂ) : pair x y 1 = y := rfl
@[simp] theorem triple₀ (x y z : ℂ) : triple x y z 0 = x := rfl
@[simp] theorem triple₁ (x y z : ℂ) : triple x y z 1 = y := rfl
@[simp] theorem triple₂ (x y z : ℂ) : triple x y z 2 = z := rfl

theorem pair_eta (x : H 2) : pair (x 0) (x 1) = x := by
  funext i
  fin_cases i <;> rfl

theorem triple_eta (x : H 3) : triple (x 0) (x 1) (x 2) = x := by
  funext i
  fin_cases i <;> rfl

theorem pair_analytic {f g : E → ℂ} (u : AnalyticAt ℂ f a) (v : AnalyticAt ℂ g a) :
    AnalyticAt ℂ (fun b => pair (f b) (g b)) a := by
  apply (analyticAt_pi_iff (f := fun i b => pair (f b) (g b) i)).mpr
  intro i
  fin_cases i
  · exact u
  exact v

theorem triple_analytic {f g k : E → ℂ} (u : AnalyticAt ℂ f a) (v : AnalyticAt ℂ g a)
    (w : AnalyticAt ℂ k a) : AnalyticAt ℂ (fun b => triple (f b) (g b) (k b)) a := by
  apply (analyticAt_pi_iff (f := fun i b => triple (f b) (g b) (k b) i)).mpr
  intro i
  fin_cases i
  · exact u
  · exact v
  exact w

theorem projection (i : Fin m) (x : H m) : AnalyticAt ℂ (fun z : H m => z i) x :=
  (analyticAt_pi_iff (f := fun j (z : H m) => z j)).mp analyticAt_id i

abbrev affine (n : ℕ) := (Atlas.plain n).object

theorem complex (n : ℕ) : IsComplexSpace (affine n) :=
  example_2_31_i (Atlas.plain n).manifold

def arrow {f : H m → H n} (v : ∀ x, AnalyticAt ℂ f x) : affine m ⟶ affine n :=
  Atlas.morphism (A := Atlas.plain m) (B := Atlas.plain n) (F := f)
    (fun x => regular_plain.mpr (plain_iff.mpr (v x)))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets
