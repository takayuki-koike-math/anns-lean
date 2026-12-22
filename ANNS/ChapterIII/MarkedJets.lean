module

public import ANNS.ChapterIII.MarkedModelJets

/-! # ANNS III.2.71–72. Intrinsic derivatives as locally finitely generated systems on a complex manifold -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2110000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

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

open SurfaceDescent.Curve
open scoped ENat
variable {p : Ω}

variable {P Q : System R}
attribute [local instance] Patch.immersion

def System.pull (π : T ⟶ R) (P : System R) : System T :=
  fun y => Ideal.map (Pullback.sharp π y) (P (π.val.base y))

theorem Local.pull (h : Local P) (π : T ⟶ R) : Local (System.pull π P) := by
  have e : System.pull π P = (extendIdeal π (conditions P)).atPoint := by
    funext y
    rw [extended_stalk,h.stalk]
    rfl
  rw [e]
  exact local_iff.mpr (extend_finite π h.finite)

theorem Local.image (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : Local (System.pull i P)) (y : T.space) :
    ∃ U : Opens R.space, i.val.base y ∈ U ∧ ∃ (n : ℕ) (s : Fin n → Sections R.space U),
      Described P U s := by
  obtain ⟨V,hy,n,s,e⟩ := h y
  refine ⟨imageOpen i V,⟨_,hy,rfl⟩,n,fun j => LocRingSpC.extend i V (s j),?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have hinj : Function.Injective (Ideal.map (Pullback.sharp i z)) :=
    Function.LeftInverse.injective (g := Ideal.comap (Pullback.sharp i z))
      fun J => J.comap_map_of_bijective _ (openStalk i z).bijective
  apply hinj
  rw [Ideal.map_span,← Set.range_comp]
  refine (e z hz).trans ?_
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext j
  exact (extend_germ i (s j) hz).symm

theorem first_pull (P : System R) (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] :
    first (System.pull i P) = System.pull i (first P) := by
  funext y
  exact diff_map (openStalk i y) (compatible i y) _

theorem Local.first_system (h : Local P) (k : IsComplexManifold R) : Local (first P) := by
  intro x
  let a := k.chart.patches x
  have t := (h.pull a.i).model_first
  rw [first_pull] at t
  rw [← a.atCenter]
  exact t.image a.i a.center

def jets (P : System R) (n : ℕ) : System R := fun x => jet (constants R x) (P x) n

theorem Local.jets (h : Local P) (k : IsComplexManifold R) (n : ℕ) :
    Local (Marked.jets P n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.first_system k

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
