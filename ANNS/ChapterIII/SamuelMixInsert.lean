module

public import ANNS.ChapterIII.SamuelMixBasic

/-! # ANNS III.2.71–72. Adjoining one further marked ideal to the family -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 865000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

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

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)
open SurfaceDescent
variable {K : Set R.space} {P : FiniteIdeal S}
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
open OpenRestriction
variable {W₀ Z₀ : Set R.space} {A' : FiniteIdeal R}
attribute [local instance] Patch.immersion
open Dimension
variable {δ : Dimension.Value}
variable {g : IsComplexManifold R} {l : ℕ}
open PointPrincipal
open Components

variable {V₁ : Opens M.ideal.object.space}

variable {K₀ : Set R.space} {d₀ : ℕ}

variable {F G₀ : List (FiniteIdeal R)}

variable {t : Route q k}

open ComplexTangent
variable {H₀ : ℕ → ℕ} {p : Ω}
variable {Γ : Comparisons R}

variable {V₀ : ι → FiniteIdeal R} {d₁ : ι → ℕ} {s₀ : Finset ι}

theorem Mixture.insert (p : Mixture Γ A V₀ d₁ s₀ M n) (h : IsComplexManifold R)
    (j₀ : ι) (hj : j₀ ∉ s₀) (a : Γ.Keeps (V₀ j₀)) (v : 0 < d₁ j₀) :
    Mixture Γ A V₀ d₁ (insert j₀ s₀) (M.mix n (V₀ j₀) (d₁ j₀)) (n * d₁ j₀) := by
  refine ⟨Nat.mul_pos p.positive v,Comparisons.Keeps.mix p.kept a _ _,dense_mix h p.dense p.positive v _,?_⟩
  intro T π k r N f
  obtain ⟨D,E,l,u,rfl⟩ := f.split_mix h p.positive v
  obtain ⟨B,F,b,e,t⟩ := p.split l
  have w (i : ι) (hi : i ∈ s₀) : Function.update F j₀ E i = F i :=
    Function.update_of_ne (fun q : i = j₀ => hj (q ▸ hi)) _ _
  refine ⟨B,Function.update F j₀ E,b,?_,?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | g
    · rwa [Function.update_self]
    rw [w i g]
    exact e i g
  intro y
  rw [FiniteIdeal.locus_mix (r.manifold h) p.positive v,mem_inter_iff,t,
    Finset.forall_mem_insert,Function.update_self]
  constructor
  · rintro ⟨⟨g,z⟩,q⟩
    exact ⟨g,q,fun i hi => by rw [w i hi]; exact z i hi⟩
  rintro ⟨g,q,z⟩
  exact ⟨⟨g,fun i hi => by simpa only [w i hi] using z i hi⟩,q⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
