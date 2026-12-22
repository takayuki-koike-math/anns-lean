module

public import ANNS.ChapterIII.SpherePointDivisor

/-! # ANNS v1.2 p.517, III.2.178. The tangent section has divisor twice the point at infinity -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open Set Filter
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.ComplexGeometry.SphereDifferential

open TopologicalSpace Atlas HolBundle HolBundle.Presentation
open ComplexTangent Tangent Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped ContDiff ComplexOrder

open CanonicalCoordinates KodairaEmbedding
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X} {B : Atlas Y}
    (b : A.Pure 1) {x : X} {c d : OpenPartialHomeomorph X (H 1)}


open ANNS.Projective ProjectiveAtlas ProjectiveMetric
open AnalyticGeometry
open EllipticDifferential (through through_admits through_source through_jac)

variable (e : A.Biholo (standard 1))

open CategoryTheory AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterII.SheafModules
open Descent
open Descent.Frame (sec resM)
open AnalyticGeometry.CurveIndex AnalyticGeometry.LocalEquation
open QuotientCoherence (germAt)

open Principal
open scoped nonZeroDivisors
variable [T2Space X] [SecondCountableTopology X]



abbrev equations := Section.equations (R:=A.object) (frames b e) (sheafSection b e)

/-- Compare the germs everywhere. The sign is a unit at infinity. -/
theorem germ_square (y : X) :
    Associated ((equations b e).germ y) (infinityEquation b e y ^ 2) := by
  by_cases hy : y = infinity e
  · subst y
    refine (Section.germ_assoc (R:=A.object) (frames b e) (sheafSection b e)
      (i:=(1:Fin 2)) ⟨infinity e,infinity_mem e⟩).trans (zero_germ b e)
  have h0 := (finite_iff e).mpr hy
  refine (Section.germ_assoc (R:=A.object) (frames b e) (sheafSection b e)
    (i:=(0:Fin 2)) ⟨y,h0⟩).trans ?_
  change Associated (germAt A.object h0 (entry b e 0)) _
  rw [trivial_first,map_one]
  exact (associated_one_iff_isUnit.mpr ((equation_unit b e hy).pow 2)).symm

variable [ConnectedSpace X]
local instance carrierConnected : PreconnectedSpace A.object.space :=
  inferInstanceAs (PreconnectedSpace X)

abbrev fieldDivisor : Cartier.Divisor A.object :=
  Section.divisor (frames b e) (sheafSection b e) A.manifold (sheafSection_ne b e)

theorem field_divisor :
    fieldDivisor b e = (pointDivisor A.manifold (A.pure_iff.mpr b) (infinity e)) ^ 2 := by
  apply Cartier.ext
  intro y
  rw [pow_two,map_mul]
  let h := equation_regular b e y
  change Cartier.positive
    (Section.regular (frames b e) (sheafSection b e) A.manifold (sheafSection_ne b e) y) =
      Cartier.positive h * Cartier.positive h
  rw [← Cartier.positive_mul,Cartier.same_positive,← pow_two]
  exact germ_square b e y

theorem zero_divisor : Cartier.toWeil A.manifold (fieldDivisor b e) =
    (2 : ℕ) • Principal.single (infinityPoint b e) := by
  rw [field_divisor,pow_two,Cartier.toWeil_mul,point_order,two_smul]

theorem tangent_class :
    Line.cl (Tangent.bundle b) = (2:ℕ) • lineOf A.manifold (Principal.single (infinityPoint b e)) := by
  rw [← map_nsmul,← zero_divisor]
  change Line.cl (Tangent.bundle b) =
    Cartier.Twist.pic (Cartier.ofWeil A.manifold (Cartier.toWeil A.manifold (fieldDivisor b e)))
  rw [Cartier.ofWeil_toWeil]
  change Descent.lineClass (Tangent.bundle b).sheaf (Tangent.bundle b).rank =
    Cartier.Twist.pic (fieldDivisor b e)
  unfold fieldDivisor
  symm
  exact Section.picard (R:=A.object) (M:=(Tangent.bundle b).sheaf) (frames b e) (sheafSection b e) A.manifold
    (sheafSection_ne b e) (Tangent.bundle b).rank

end ANNS.ChapterIII.ComplexGeometry.SphereDifferential
