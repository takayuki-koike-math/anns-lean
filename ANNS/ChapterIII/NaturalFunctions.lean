module

public import ANNS.ChapterIII.NaturalHighZero

/-! # ANNS III.2.71–72. Coordinate sections on the singular surface and the test curves -/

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
variable {u : ∀ x, AnalyticAt ℂ φ x}

open LocalCoordinates

/-- Evaluate a global section at a point. -/
def atPoint (R : LocRingSpC) (x : R.space) : Sections R.space ⊤ →+* ℂ :=
  (R.germValue x).comp (globalGerm R x)

theorem atPoint_scalar (R : LocRingSpC) (x : R.space) (c : ℂ) :
    atPoint R x (R.scalar c) = c := scalar_value R x c

theorem atPoint_pull (f : S ⟶ R) (z : S.space) (s : Sections R.space ⊤) :
    atPoint S z (LocalCoordinates.pull f s) = atPoint R (f.val.base z) s :=
  value_pull f z s

theorem section_ext (h : IsComplexSpace R) (r : Reduced R)
    {s t : Sections R.space ⊤} (e : ∀ x, atPoint R x s = atPoint R x t) : s = t :=
  ReducedFunctions.ext h r (fun z => e z.val)

def firstAxis : Sections (affine 3).space ⊤ :=
  (Atlas.plain 3).ofGood ⊤ (fun z => z 0) (fun z _ => plain_iff.mpr (projection 0 z))

def difference (φ : ℂ → ℂ) (c : ℂ) : Sections (surface φ).space ⊤ :=
  LocalCoordinates.pull (position φ) firstAxis - (surface φ).scalar (c^2)

theorem difference_value (φ : ℂ → ℂ) (c : ℂ) (z : (surface φ).space) :
    atPoint (surface φ) z (difference φ c) = point z 0 - c^2 := by
  rw [difference,map_sub,atPoint_scalar,atPoint_pull]
  exact congrArg (fun v => v - c^2) (Atlas.value (A := Atlas.plain 3) (W := ⊤)
    ((Atlas.plain 3).ofGood ⊤ (fun z => z 0) (fun z _ => plain_iff.mpr (projection 0 z)))
    ⟨point z,trivial⟩)

def variableAt (O : Opens ℂ) (c : ℂ) (j : ℕ) (i : Fin 2) :
    Sections (testSpace O c j).space ⊤ :=
  LocalCoordinates.pull (up O c j) (coord (band O) i)

theorem variableAt_value (z : (testSpace O c j).space) (i : Fin 2) :
    atPoint (testSpace O c j) z (variableAt O c j i) = coords z i := by
  rw [variableAt,atPoint_pull]
  exact coord_value _ i

def shift (O : Opens ℂ) (c : ℂ) (j : ℕ) (a : ℂ) : Sections (testSpace O c j).space ⊤ :=
  variableAt O c j 0 - (testSpace O c j).scalar a

theorem shift_value (z : (testSpace O c j).space) (a : ℂ) :
    atPoint (testSpace O c j) z (shift O c j a) = coords z 0 - a := by
  rw [shift,map_sub,atPoint_scalar,variableAt_value]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets
