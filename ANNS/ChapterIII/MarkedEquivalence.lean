module

public import ANNS.ChapterIII.MarkedRouteSplit

/-! # ANNS III.2.71–72. Equality of admissible sequences and their transformed order loci -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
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

variable {A B C H₁ : FiniteIdeal R} {D E F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}

/-- A given sequence is admissible and the final order locus is Y. -/
def Route.Ends (r : Route π k) (A : FiniteIdeal R) (n : ℕ) (Y : Set T.space) : Prop :=
  ∃ D, r.Follow A n D ∧ locus D.ideal n = Y

/-- Equivalence tested on all sequences of open restrictions and smooth blowups. -/
def Equivalent (A : FiniteIdeal R) (n : ℕ) (B : FiniteIdeal R) (m : ℕ) : Prop :=
  ∀ {T : LocRingSpC} {π : T ⟶ R} {k : ℕ} (r : Route π k) (Y : Set T.space),
    r.Ends A n Y ↔ r.Ends B m Y

theorem Route.Follow.ends (f : r.Follow A n D) : r.Ends A n (locus D.ideal n) := ⟨D,f,rfl⟩

theorem Route.Ends.unique (f : r.Ends A n Y) (g : r.Ends A n X) : Y = X := by
  obtain ⟨D,u,rfl⟩ := f
  obtain ⟨E,v,rfl⟩ := g
  rw [u.unique v]

theorem Route.Follow.continue_iff (f : r.Follow A n D) {W : Set S.space} :
    (r.comp s).Ends A n W ↔ s.Ends D n W := by
  constructor
  · rintro ⟨G,⟨C,u,v⟩,e⟩
    obtain rfl := f.unique u
    exact ⟨G,v,e⟩
  rintro ⟨G,v,e⟩
  exact ⟨G,f.comp v,e⟩

namespace Equivalent

theorem refl (A : FiniteIdeal R) (n : ℕ) : Equivalent A n A n :=
  fun _ _ => Iff.rfl

theorem symm (e : Equivalent A n B m) : Equivalent B m A n := fun r Y => (e r Y).symm

theorem trans (e : Equivalent A n B m) (v : Equivalent B m C d) : Equivalent A n C d :=
  fun r Y => (e r Y).trans (v r Y)

theorem tail (e : Equivalent A n B m) (f : r.Follow A n D) (g : r.Follow B m E) :
    Equivalent D n E m := by
  intro S ρ d s W
  rw [← f.continue_iff,← g.continue_iff]
  exact e _ _

theorem compare (e : Equivalent A n B m) (f : r.Follow A n D) :
    ∃ E, r.Follow B m E ∧ locus E.ideal m = locus D.ideal n ∧ Equivalent D n E m := by
  obtain ⟨E,g,z⟩ := (e _ _).mp f.ends
  exact ⟨E,g,z,e.tail f g⟩

theorem loci (e : Equivalent A n B m) : locus A.ideal n = locus B.ideal m := by
  let i : R ⟶ R := 𝟙 R
  let _ : LocallyRingedSpace.IsOpenImmersion i.val := iso_open (Iso.refl R)
  have v (P : FiniteIdeal R) (d : ℕ) : (Route.chart i).Follow P d P :=
    P.pull_id.symm
  exact ((e _ _).mp (v A n).ends).unique (v B m).ends

theorem centres (e : Equivalent A n B m) (h : IsComplexManifold R) (z : Smooth R Z) :
    AlongCenter A.ideal Z n ↔ AlongCenter B.ideal Z m := by
  rw [centre_iff h A.finite z,centre_iff h B.finite z,e.loci]

end Equivalent

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
