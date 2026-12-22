module

public import ANNS.ChapterIII.MarkedLiftImage

/-! # ANNS III.2.71–72. Resolving a marked ideal over a specified set by a finite sequence -/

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

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)
variable {K : Set R.space}
variable {q : L ⟶ M.ideal.object} {P : FiniteIdeal L} {t : Route q k}

/-- After k permissible blowups, no point above K has order at least n.
Only isomorphisms are admitted in the chart steps. -/
def Clears (A : FiniteIdeal R) (n : ℕ) (K : Set R.space) (k : ℕ) : Prop :=
  ∃ (T : LocRingSpC) (π : T ⟶ R) (r : Route π k) (D : FiniteIdeal T),
    r.Unrestricted ∧ r.Follow A n D ∧ π.val.base '' locus D.ideal n ⊆ Kᶜ

namespace Clears

theorem start (h : IsComplexManifold R) (v : locus A.ideal n ⊆ Kᶜ) :
    Clears A n K 0 := by
  obtain ⟨r,p,f⟩ := route_id h
  refine ⟨_,_,r,_,p,f _ _,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact v hx

theorem mono (a : Clears A n K k) (v : Z ⊆ K) : Clears A n Z k := by
  obtain ⟨T,π,r,D,p,f,g⟩ := a
  exact ⟨T,π,r,D,p,f,g.trans (compl_subset_compl.mpr v)⟩

theorem prepend (u : r.Unrestricted) (f : r.Follow A n D)
    (a : Clears D n (π.val.base ⁻¹' K) d) : Clears A n K (k+d) := by
  obtain ⟨S,ρ,s,G,v,g,w⟩ := a
  refine ⟨S,_,r.comp s,G,⟨u,v⟩,f.comp g,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact w ⟨x,hx,rfl⟩

theorem step (b : Stage π Z) (a : AlongCenter A.ideal Z n)
    (w : Clears (A.up b a) n (π.val.base ⁻¹' K) d) : Clears A n K (1+d) :=
  prepend (r := .blow b) True.intro (Route.blow_follow b a) w

theorem congr (e : Equivalent A n B m) (a : Clears A n K k) : Clears B m K k := by
  obtain ⟨T,π,r,D,p,f,g⟩ := a
  obtain ⟨E,v,j,_⟩ := e.compare f
  exact ⟨T,π,r,E,p,v,by rwa [j]⟩

theorem global_iff : Clears A n univ k ↔
    ∃ (T : LocRingSpC) (π : T ⟶ R) (r : Route π k),
      r.Unrestricted ∧ r.Ends A n ∅ := by
  constructor
  · rintro ⟨T,π,r,D,p,f,g⟩
    refine ⟨T,π,r,p,D,f,?_⟩
    simpa only [compl_univ,subset_empty_iff,image_eq_empty] using g
  rintro ⟨T,π,r,p,D,f,v⟩
  exact ⟨T,π,r,D,p,f,by rw [v,image_empty]; exact empty_subset _⟩

theorem steps (h : IsComplexManifold R) (a : Clears A n K k) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (r : Route π k) (D : FiniteIdeal T),
      Steps π (locus A.ideal n) k ∧ IsComplexManifold T ∧ r.Follow A n D ∧
      ∀ y, π.val.base y ∈ K → y ∉ locus D.ideal n := by
  obtain ⟨T,π,r,D,p,f,g⟩ := a
  exact ⟨T,π,r,D,f.steps h p,r.manifold h,f,fun y v u => g ⟨y,u,rfl⟩ v⟩

end Clears

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
