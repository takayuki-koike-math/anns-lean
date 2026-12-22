module

public import ANNS.ChapterIII.MonomialPullTotal

/-! # ANNS III.2.71–72. Collecting exceptional powers in a product of arbitrary monomial factors -/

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

theorem raised_prod {M : Type} [CommMonoid M] (f : ι → M) (g : Option ι → M)
    (h₁ : ∀ i ∈ C, f i = g (some i) * g none)
    (h₂ : ∀ i ∉ C, f i = g (some i)) (u : ι → ℕ) :
    (∏ i, f i ^ u i) = ∏ i, g i ^ raise C u i := by
  have h (i : ι) : f i ^ u i =
      (if i ∈ C then g none ^ u i else 1) * g (some i) ^ u i := by
    by_cases hi : i ∈ C
    · rw [h₁ i hi,mul_pow,ite_eq_left hi,mul_comm]
    rw [h₂ i hi,ite_eq_right hi,one_mul]
  rw [Fintype.prod_option]
  simp only [h,Finset.prod_mul_distrib,raise]
  rw [Finset.prod_ite_mem,Finset.univ_inter,Finset.prod_pow_eq_pow_sum]

def term (D : ι → Set R.space) (p : R.space) (u : ι → ℕ) : Ideal (LocalRing R p) :=
  ∏ i, branch D p i ^ u i

def Presented (I : DefiningIdeal R) (D : ι → Set R.space) (w : σ → ι → ℕ) : Prop :=
  ∀ p, I.atPoint p = ⨆ t, term D p (w t)

theorem Boundary.pull_term (h : Boundary D) (hc : C.Nonempty)
    (d : Stage π (stratum D C)) (z : T.space) (u : ι → ℕ) :
    Ideal.map (Pullback.sharp π z) (term D (π.val.base z) u) =
      term (upstairs π D C) z (raise C u) := by
  let f := Pullback.sharp π z
  change Ideal.mapHom f (∏ i, branch D (π.val.base z) i ^ u i) = _
  rw [map_prod]
  simp only [map_pow]
  exact raised_prod (C := C) (fun i => Ideal.map f (branch D (π.val.base z) i))
    (branch (upstairs π D C) z) (fun _ hi => h.pull_tied d hi z)
    (fun _ hi => h.pull_free hc d hi z) u

theorem Presented.up (e : Presented I D w) (h : Boundary D) (hc : C.Nonempty)
    (d : Stage π (stratum D C)) :
    Presented (extendIdeal π I) (upstairs π D C) (update C w) := by
  intro z
  rw [extended_stalk,e,Ideal.map_iSup]
  exact iSup_congr fun t => h.pull_term hc d z (w t)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
