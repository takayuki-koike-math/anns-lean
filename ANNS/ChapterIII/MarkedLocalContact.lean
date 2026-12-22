module

public import ANNS.ChapterIII.MarkedLinearSection

/-! # ANNS III.2.71–72. Local contact at each point of exact order, with a prescribed tangent equation -/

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

variable (g : IsComplexManifold R)

include g

theorem prescribe_contact {z : LocalRing R x} (e : z ∈ (A.derived g n).atPoint x)
    (hz : z ∉ maximalIdeal (LocalRing R x) ^ 2) :
    ∃ (T : LocRingSpC) (i : T ⟶ R) (_hi : LocallyRingedSpace.IsOpenImmersion i.val)
      (B : FiniteIdeal T) (y : T.space) (hy : i.val.base y = x),
        Contact (OpenRestriction.manifold i g) (A.pull i) n B ∧
        B.atPoint y = Ideal.map (Pullback.sharp i y) (Ideal.span {cast (congrArg (LocalRing R) hy.symm) z}) := by
  obtain ⟨T,i,hi,B,y,hy,w,f,t⟩ := realize_linear g e hz
  rw [FiniteIdeal.derived_open] at f
  exact ⟨T,i,hi,B,y,hy,⟨w,f⟩,t⟩

theorem local_contact (w : SurfaceDescent.HasOrder (A.atPoint x) (1+n)) :
    ∃ (T : LocRingSpC) (i : T ⟶ R) (_hi : LocallyRingedSpace.IsOpenImmersion i.val)
      (B : FiniteIdeal T) (y : T.space), i.val.base y = x ∧
        Contact (OpenRestriction.manifold i g) (A.pull i) n B ∧ y ∈ B.ideal.support := by
  have wx : x ∈ locus A.ideal (1+n) := w.bound
  have w' : SurfaceDescent.HasOrder (A.atPoint x) (n+1) := Nat.add_comm 1 n ▸ w
  obtain ⟨z,hz,_,ht⟩ := linear_member g A.finite (x := x) (n := n) w'.bound w'.sharp
  obtain ⟨T,i,hi,B,y,hy,c,_⟩ := prescribe_contact g (A := A) (n := n) hz ht
  refine ⟨T,i,hi,B,y,hy,c,c.subset ?_⟩
  change y ∈ locus (extendIdeal i A.ideal) _
  rwa [locus_open,mem_preimage,hy]

theorem contact_iff (wx : x ∈ locus A.ideal (1+n)) :
    (∃ (T : LocRingSpC) (i : T ⟶ R) (_hi : LocallyRingedSpace.IsOpenImmersion i.val)
      (B : FiniteIdeal T) (y : T.space), i.val.base y = x ∧
        Contact (OpenRestriction.manifold i g) (A.pull i) n B) ↔
      x ∉ locus A.ideal (1+n+1) := by
  constructor
  · rintro ⟨T,i,hi,B,y,rfl,c⟩ hx
    apply c.maximal y
    change y ∈ locus (extendIdeal i A.ideal) _
    rwa [locus_open]
  intro hn
  obtain ⟨T,i,hi,B,y,e,c,_⟩ := local_contact g (A := A) (x := x) (n := n) ⟨wx,hn⟩
  exact ⟨T,i,hi,B,y,e,c⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
