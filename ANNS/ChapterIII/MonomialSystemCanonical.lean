module

public import ANNS.ChapterIII.MonomialSystemDickson

/-! # ANNS III.2.71–72. Coherence, compatibility with blow-ups and global resolution without a finite list of terms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2030000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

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

variable {R' : LocRingSpC} {p : Ω} {a : Form R Z x m (n+1)}

attribute [local instance] Panel.immersion
variable {W : Set R.space} (c : Panel π y a)

open Along
variable {i j : Fin m} {A B : Set R.space}

variable {i₀ : ι} {u : ι → ℕ} {w : σ → ι → ℕ}

variable [Fintype ι]

variable {K : Set R.space}

theorem Presented.coherence (e : Presented I D w) (h : Boundary D) : I.IsCoherent := by
  let _ := finite_basis w
  exact (e.basis h).coherent h

theorem Boundary.ideal_coherent (h : Boundary D) (w : σ → ι → ℕ) :
    (ideal D w).IsCoherent := (h.presentation w).coherence h

theorem Boundary.finite_system (h : Boundary D) (w : σ → ι → ℕ) :
    ideal D w = ideal D (basisWeight w) :=
  (Presented.unique h).mp ((h.presentation w).basis h)

theorem Boundary.system_pull (h : Boundary D) (w : σ → ι → ℕ)
    (hc : C.Nonempty) (d : Stage π (stratum D C)) :
    extendIdeal π (ideal D w) = ideal (upstairs π D C) (update C w) :=
  (Presented.unique (h.up hc d)).mp ((h.presentation w).up h hc d)

theorem Boundary.system_open (h : Boundary D) (w : σ → ι → ℕ)
    (f : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion f.val] :
    extendIdeal f (ideal D w) = ideal (inverse f D) w :=
  (Presented.unique (h.restrict f)).mp ((h.presentation w).restrict f)

theorem Boundary.system_dense [Nonempty σ] (h : Boundary D) (w : σ → ι → ℕ) :
    Dense (ideal D w).supportᶜ := (h.presentation w).dense h

theorem Presented.resolution [Nonempty σ] (e : Presented I D w) (h : Boundary D) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogResolution I π := by
  let _ := finite_basis w
  let _ := nonempty_basis w
  exact (e.basis h).resolve h (e.coherence h).1

theorem Boundary.resolution [Nonempty σ] (h : Boundary D) (w : σ → ι → ℕ) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogResolution (ideal D w) π :=
  (h.presentation w).resolution h

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
