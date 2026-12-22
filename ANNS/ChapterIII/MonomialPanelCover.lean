module

public import ANNS.ChapterIII.MonomialPanelOrder

/-! # ANNS III.2.71–72. Covering the product with ordinary affine charts of the point blow-up -/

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

variable (P : Data (affine m) (affine (n+1))) (Q : Data (affine m) (totalModel n))

theorem point_cover (z : (totalModel n).space) :
    ∃ (i : Fin (n+1)) (u : Coordinates.window (originPoint n) i),
      (Coordinates.enter (originPoint n) i).val.base u = z := by
  let c := standard n
  obtain ⟨i,hi⟩ := ProjectiveAtlas.cover (basis n) (c.inner z).proj
  let b := Coordinates.panel (originPoint n) i
  have hz : c.proj z ∈ c.e.source :=
    ⟨mem_subchart _ (originPoint n) (c.proj z),mem_univ _⟩
  have hb : z ∈ b.e.source := ⟨hz,hi⟩
  exact ⟨i,⟨_,b.e.map_source hb⟩,b.e.left_inv hb⟩

abbrev ratioDomain (m : ℕ) (i : Fin (n+1)) :=
  box (⊤ : Opens (H m)) (Coordinates.window (originPoint n) i)

abbrev ratioBlock (m : ℕ) (i : Fin (n+1)) :=
  productBlock (⊤ : Opens (H m)) (Coordinates.window (originPoint n) i)

def ratioMap (i : Fin (n+1)) : model (ratioDomain m i) ⟶ Q.obj :=
  Q.enter (ratioBlock m i) (𝟙 _) (Coordinates.enter (originPoint n) i)

theorem ratioMap_open (i : Fin (n+1)) :
    LocallyRingedSpace.IsOpenImmersion (ratioMap Q i).val := by
  let _ : LocallyRingedSpace.IsOpenImmersion (𝟙 _ : model (⊤ : Opens (H m)) ⟶ model (⊤ : Opens (H m))).val :=
    iso_open (Iso.refl (affine m))
  let _ : LocallyRingedSpace.IsOpenImmersion (Coordinates.enter (originPoint n) i).val :=
    param_open (Coordinates.admitted (originPoint n) i)
  exact Q.enter_open (ratioBlock m i) (𝟙 _) (Coordinates.enter (originPoint n) i)

theorem ratio_cover (z : Q.obj.space) :
    ∃ (i : Fin (n+1)) (q : ratioDomain m i), (ratioMap Q i).val.base q = z := by
  obtain ⟨i,u,hu⟩ := point_cover (Q.right.val.base z)
  let p : (⊤ : Opens (H m)) := Q.left.val.base z
  have hp := concat_mem p u
  refine ⟨i,⟨_,hp⟩,Q.embedding.injective ?_⟩
  exact (Q.enter_at (ratioBlock m i) (𝟙 _) (Coordinates.enter (originPoint n) i) p u hp).trans
    (Prod.ext rfl hu)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
