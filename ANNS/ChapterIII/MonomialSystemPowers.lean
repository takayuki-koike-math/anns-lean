module

public import ANNS.ChapterIII.MonomialSystemLocal

/-! # ANNS III.2.71–72. Simultaneous powers of arbitrarily many coordinate ideals -/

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

def powers (C : Finset ι) (d : C → ℕ) (t : C) (i : ι) : ℕ := if i = t.val then d t else 0

theorem power_term (D : ι → Set R.space) (p : R.space) (d : C → ℕ) (t : C) :
    term D p (powers C d t) = branch D p t.val ^ d t := by
  rw [term,Finset.prod_eq_single t.val]
  · simp [powers]
  · intro i _ hi
    simp [powers,hi]
  exact fun h => False.elim (h (Finset.mem_univ _))

theorem Boundary.power_stalk (h : Boundary D) (p : R.space) (d : C → ℕ) :
    (ideal D (powers C d)).atPoint p = ⨆ t : C, branch D p t.val ^ d t :=
  (h.presentation _ p).trans (iSup_congr (power_term D p d))

theorem Boundary.power_support (h : Boundary D) (d : C → ℕ) (hd : ∀ t, 0 < d t) :
    (ideal D (powers C d)).support = stratum D C := by
  ext p
  rw [(h.presentation _).support h]
  constructor
  · intro hp i hi
    obtain ⟨l,hl,he⟩ := hp ⟨i,hi⟩
    have e : l = i := by
      by_contra hn
      simp [powers,hn] at he
    exact e ▸ hl
  intro hp t
  exact ⟨t.val,hp t.val t.property,by simpa only [powers,↓reduceIte] using hd t⟩

theorem Boundary.power_pull (h : Boundary D) (d : ℕ) (hc : C.Nonempty)
    (a : Stage π (stratum D C)) (z : T.space) :
    (extendIdeal π (ideal D (powers C (fun _ => d)))).atPoint z =
      (vanishing T (π.val.base ⁻¹' stratum D C)).atPoint z ^ d := by
  have k := h.up hc a
  rw [extended_stalk,h.power_stalk,Ideal.map_iSup]
  change _ = branch (upstairs π D C) z none ^ d
  apply le_antisymm
  · refine iSup_le fun t => ?_
    rw [Ideal.map_pow,h.pull_tied a t.property,mul_pow]
    exact Ideal.mul_le_right
  obtain ⟨i,hi,he⟩ := h.missing hc (universal a) z
  apply le_iSup_of_le (⟨i,hi⟩ : C)
  rw [Ideal.map_pow,h.pull_tied a hi,k.unit_iff.mpr he,Ideal.top_mul]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
