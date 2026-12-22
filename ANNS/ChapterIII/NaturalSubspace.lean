module

public import ANNS.ChapterIII.NaturalExt

/-! # ANNS III.2.71–72. Maps into a reduced subspace and a graph criterion for smoothness -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 890000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower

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

open Reduction Monomial.Separation SurfaceDescent.Curve
variable {A B C K : Set R.space} {W Y : Set T.space} {P : Set S.space}
variable {f : S ⟶ R} {g : L ⟶ S} {q : S.space} {o : L.space}

abbrev subspace (R : LocRingSpC) (A : Set R.space) : LocRingSpC := (vanishing R A).object

abbrev emb (R : LocRingSpC) (A : Set R.space) : subspace R A ⟶ R :=
  (vanishing R A).inclusionMap

theorem member (a : AnalyticSubset R A) (z : (subspace R A).space) :
    (emb R A).val.base z ∈ A :=
  (support_vanishing a).le z.property

def into (h : IsComplexSpace S) (r : Reduced S) (f : S ⟶ R)
    (i : ∀ z, f.val.base z ∈ A) : S ⟶ subspace R A :=
  (vanishing R A).lift f (vanish_image h r f (range_subset_iff.mpr i))

theorem into_comp (h : IsComplexSpace S) (r : Reduced S) (f : S ⟶ R)
    (i : ∀ z, f.val.base z ∈ A) : into h r f i ≫ emb R A = f :=
  (vanishing R A).lift_comp _ _

theorem into_base (h : IsComplexSpace S) (r : Reduced S) (f : S ⟶ R)
    (i : ∀ z, f.val.base z ∈ A) (z : S.space) :
    (emb R A).val.base ((into h r f i).val.base z) = f.val.base z :=
  (vanishing R A).lift_base _ _ _

theorem smooth_graph (h : IsComplexSpace R) (a : AnalyticSubset R A)
    (g : IsComplexManifold S) (j : S ⟶ R) (p : R ⟶ S)
    (i : ∀ z, j.val.base z ∈ A) (l : Function.LeftInverse p.val.base j.val.base)
    (v : ∀ x ∈ A, j.val.base (p.val.base x) = x) : Smooth R A := by
  have s := example_2_31_i g
  have r := Components.manifold_reduced g
  let u := into s r j i
  let t := emb R A ≫ p
  obtain ⟨_,c,d,_⟩ := canonical h a
  have e : u ≫ t = 𝟙 S :=
    equal_base s r fun z => (congrArg p.val.base (into_base s r j i z)).trans (l z)
  have e' : t ≫ u = 𝟙 (subspace R A) := by
    apply equal_base c d
    intro z
    exact Subtype.ext ((into_base s r j i (t.val.base z)).trans (v _ (member a z)))
  let b : S ≅ subspace R A := ⟨u,t,e,e'⟩
  refine ⟨a,fun x hx => ?_⟩
  obtain ⟨n,hn⟩ := g.chart (p.val.base x)
  exact ⟨n,b.hom.val.base (p.val.base x),(into_base s r j i _).trans (v x hx),
    hn.ofIsoAt b rfl⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower
