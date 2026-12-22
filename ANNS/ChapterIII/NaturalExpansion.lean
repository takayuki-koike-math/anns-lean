module

public import ANNS.ChapterIII.NaturalLink

/-! # ANNS III.2.71–72. Local expansions and the commuting maps to the singular curve -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1190000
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

/-- Local factorization of the second parametrizing coordinate, on a
neighborhood where both punctured arcs avoid the prescribed analytic part. -/
structure Expansion (u : ∀ x, AnalyticAt ℂ φ x) (D : Set (surface φ).space)
    (O : Opens ℂ) (c : ℂ) (j : ℕ) (r : ℂ → ℂ) : Prop where
  center : c ∈ O
  regular : ∀ w ∈ O, AnalyticAt ℂ r w
  factorization : ∀ w ∈ O, (w-c)^(j+1)*r w = w*φ (w^2)
  avoid : ∀ w ∈ O, w ≠ c → ν u w ∉ D ∧ ν u (-w) ∉ D

def nextCoeff (c : ℂ) (r : ℂ → ℂ) : ℂ → ℂ := fun w => (w-c)*r w

theorem Expansion.lower (l : Expansion u D O c (j+1) r₀) :
    Expansion u D O c j (nextCoeff c r₀) := by
  refine ⟨l.center,fun w h => (analyticAt_id.sub analyticAt_const).mul (l.regular w h),?_,l.avoid⟩
  intro w h
  rw [nextCoeff,← mul_assoc,← pow_succ,l.factorization w h]

def parametrization (r : ℂ → ℂ) (p : H 2) : H 3 := triple ((p 0)^2) (p 1 * r (p 0)) 0

theorem parametrization_analytic (h : AnalyticAt ℂ r₀ (p 0)) :
    AnalyticAt ℂ (parametrization r₀) p :=
  triple_analytic ((projection 0 p).pow 2)
    ((projection 1 p).mul (h.comp (f := fun z : H 2 => z 0) (projection 0 p))) analyticAt_const

def testArrow (hr : ∀ w ∈ O, AnalyticAt ℂ r₀ w) : model (band O) ⟶ affine 3 :=
  Atlas.morphism (A := domain (band O)) (B := Atlas.plain 3)
    (F := fun p => parametrization r₀ p.val)
    (fun p => regular_plain.mpr ((domain_iff (u := parametrization r₀) (fun _ => rfl)).mpr
      (parametrization_analytic (hr _ p.property))))

def Expansion.morphism (l : Expansion u D O c j r₀) : testSpace O c j ⟶ surface φ :=
  into (R := affine 3) (A := locus φ) (test_complex O c j) (test_reduced O c j)
    (up O c j ≫ testArrow l.regular) (fun _ => Or.inl rfl)

theorem Expansion.position (l : Expansion u D O c j r₀) (z : (testSpace O c j).space) :
    point (l.morphism.val.base z) = parametrization r₀ (coords z) :=
  into_base (R := affine 3) (A := locus φ) (test_complex O c j) (test_reduced O c j)
    (up O c j ≫ testArrow l.regular) (fun _ => Or.inl rfl) z

theorem Expansion.commutes (l : Expansion u D O c (j+1) r₀) :
    link O c j ≫ l.morphism = l.lower.morphism := by
  apply equal_base (test_complex O c j) (test_reduced O c j)
  intro z
  apply point_inj
  change point (l.morphism.val.base ((link O c j).val.base z)) = _
  rw [l.position,link_coords,l.lower.position]
  simp only [parametrization,compressPoint,pair₀,pair₁,nextCoeff]
  rw [mul_assoc,mul_left_comm]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets
