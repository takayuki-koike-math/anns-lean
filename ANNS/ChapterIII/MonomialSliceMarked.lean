module

public import ANNS.ChapterIII.MonomialBasisCenter

/-! # ANNS III.2.71–72. A distinguished hypersurface and the residual labels. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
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
variable {W : Set R.space} {i : ι} {k : ℕ}

open Marked Marked.Divisorial
variable {E : σ → Set R.space} {p₀ : Ω} {s₀ : Finset (Fin m)}
    {f : model Ω ⟶ R}
attribute [local instance] Patch.immersion

variable {j : model Ω ⟶ R} {d : ℕ}

variable {M N : FiniteIdeal R} {P : FiniteIdeal T}
    {q : M.ideal.base} {j₀ : ι}

def augmented (Z : Set R.space) (D : ι → Set R.space) : Option ι → Set R.space
  | none => Z
  | some i => D i

theorem selected_augmented [Fintype ι] (Z : Set R.space) (D : ι → Set R.space) :
    selected (augmented Z D) Finset.univ = Z ∪ selected D Finset.univ := by
  ext x
  constructor
  · rintro ⟨_|i,_,hx⟩
    · exact Or.inl hx
    exact Or.inr ⟨i,Finset.mem_univ _,hx⟩
  rintro (h|⟨i,_,h⟩)
  · exact ⟨none,Finset.mem_univ _,h⟩
  exact ⟨some i,Finset.mem_univ _,h⟩

theorem inverse_augmented (π : T ⟶ R) (Z : Set R.space) (D : ι → Set R.space) :
    inverse π (augmented Z D) = augmented (π.val.base ⁻¹' Z) (inverse π D) := by
  funext i
  cases i <;> rfl

def keep (Z : Set R.space) (D : ι → Set R.space) (x : R.space) :
    through D x ↪ through (augmented Z D) x where
  toFun i := ⟨some i.val,i.property⟩
  inj' := by
    intro i k e
    exact Subtype.ext (Option.some.inj (congrArg (fun u : through (augmented Z D) x => u.val) e))

def head (D : ι → Set R.space) (hx : x ∈ Z) : through (augmented Z D) x := ⟨none,hx⟩

theorem keep_ne (D : ι → Set R.space) (hx : x ∈ Z) (i : through D x) :
    keep Z D x i ≠ head D hx :=
  by
    intro e
    have u : some i.val = none := congrArg (fun u : through (augmented Z D) x => u.val) e
    cases u

theorem Boundary.forget (h : Boundary (augmented Z D)) : Boundary D := by
  refine ⟨h.manifold,fun i => h.analytic (some i),fun x => ?_⟩
  obtain ⟨a⟩ := h.charts x
  exact ⟨⟨a.dim,a.dom,a.map,a.immersion,a.p,a.zero,a.here,(keep Z D x).trans a.slot,
    fun i => a.plane (some i)⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
