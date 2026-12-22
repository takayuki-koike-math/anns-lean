module

public import ANNS.ChapterIII.MonomialPullResolution

/-! # ANNS III.2.71–72. Simultaneous local defining equations for a labelled family -/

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

structure Equations (D : ι → Set R.space) (U : Opens R.space) where
  eqn : ι → Sections R.space U
  generates : ∀ i, Generates (vanishing R (D i)) (eqn i)

theorem Boundary.equations (h : Boundary D) (p : R.space) :
    ∃ U : Opens R.space, p ∈ U ∧ Nonempty (Equations D U) := by
  have ht (i : ι) := exists_generator (R := R) (A := D i)
    ⟨h.manifold,h.analytic i,(h.one i).2⟩ p
  choose V hp f hf using ht
  have hn : ∀ᶠ q in 𝓝 p, ∀ i, q ∈ V i :=
    eventually_all.mpr fun i => (V i).isOpen.eventually_mem (hp i)
  obtain ⟨W,hw,ho,hp'⟩ := mem_nhds_iff.mp hn
  let U : Opens R.space := ⟨W,ho⟩
  have hi (i : ι) : U ≤ V i := fun _ hx => hw hx i
  exact ⟨U,hp',⟨fun i => R.space.presheaf.map (homOfLE (hi i)).op (f i),
    fun i => (hf i).1.cut_section (hi i)⟩⟩

namespace Equations

variable (a : Equations D U)

def product (u : ι → ℕ) := ∏ i, a.eqn i ^ u i

theorem germ (u : ι → ℕ) (p : U) :
    term D p.val u = Ideal.span {germAt R p.property (a.product u)} := by
  have he (i : ι) : branch D p.val i ^ u i =
      Ideal.span {germAt R p.property (a.eqn i) ^ u i} := by
    rw [branch,a.generates i p,Ideal.span_singleton_pow]
  rw [term,product,map_prod]
  simp only [he,map_pow]
  exact Ideal.prod_span_singleton _ _

end Equations

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
