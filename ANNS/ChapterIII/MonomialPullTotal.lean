module

public import ANNS.ChapterIII.MonomialPullDescend

/-! # ANNS III.2.71–72. Exact stalk formula for each reduced labelled ideal -/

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

def branch (D : ι → Set R.space) (p : R.space) (l : ι) : Ideal (LocalRing R p) :=
  (vanishing R (D l)).atPoint p

theorem Boundary.unit_iff (h : Boundary D) :
    branch D x i₀ = ⊤ ↔ x ∉ D i₀ := by
  rw [← support_vanishing (h.analytic i₀)]
  change _ ↔ ¬ (vanishing R (D i₀)).atPoint x ≠ ⊤
  exact not_not.symm

theorem Boundary.pull_tied (h : Boundary D)
    (d : Stage π (stratum D C)) (hi : i₀ ∈ C) (z : T.space) :
    Ideal.map (Pullback.sharp π z) (branch D (π.val.base z) i₀) =
      branch (upstairs π D C) z (some i₀) * branch (upstairs π D C) z none := by
  unfold branch
  rw [← extended_stalk]
  by_cases hy : π.val.base z ∈ stratum D C
  · have hc : C.Nonempty := ⟨i₀,hi⟩
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.card_pos.mpr hc))
    obtain ⟨m,⟨b⟩⟩ := h.align hy hn
    obtain ⟨t⟩ := panel_at b.chart (universal d) (y := z) rfl
    exact t.containing (b.chosen ⟨i₀,hi⟩)
  have hz : z ∉ (vanishing T (upstairs π D C none)).support := by
    rw [upstairs,support_vanishing (analytic_preimage (h.intersection C) π)]
    exact hy
  rw [DefiningIdeal.off_support _ hz,Ideal.mul_top]
  exact away_ideal d.over.away (h.closed i₀) hy

theorem Boundary.pull_free (h : Boundary D) (hc : C.Nonempty)
    (d : Stage π (stratum D C)) (hi : i₀ ∉ C) (z : T.space) :
    Ideal.map (Pullback.sharp π z) (branch D (π.val.base z) i₀) =
      branch (upstairs π D C) z (some i₀) := by
  by_cases hp : π.val.base z ∈ D i₀
  · unfold branch
    rw [← extended_stalk]
    by_cases hy : π.val.base z ∈ stratum D C
    · obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.card_pos.mpr hc))
      obtain ⟨m,⟨b⟩⟩ := h.align hy hn
      obtain ⟨t⟩ := panel_at b.chart (universal d) (y := z) rfl
      obtain ⟨k,hk⟩ := b.free ⟨i₀,hp⟩ hi
      apply t.transverse (k := k)
      intro v
      rw [b.on hp,hk]
    exact away_ideal d.over.away (h.closed i₀) hy
  rw [h.unit_iff.mpr hp,Ideal.map_top]
  have hz : upstairs π D C (some i₀) = π.val.base ⁻¹' D i₀ := (h.unchanged hc (universal d) hi).symm
  rw [branch,hz]
  exact (DefiningIdeal.off_support _ (by
    rw [support_vanishing (analytic_preimage (h.analytic i₀) π)]
    exact hp)).symm

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
