module

public import ANNS.ChapterIII.PointLiftIdentities

/-! # ANNS III.2.71–72. The local morphism to an affine chart of the point blow-up -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates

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
variable {Ω : Opens (H m)} {D : Opens (H (n+1))} {p : D}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open Atlas ChartModel

def row (a : Sections R.space ⊤) (b : Fin n → Sections R.space ⊤) :
    Fin (n+1) → Sections R.space ⊤ := Fin.lastCases a b

theorem last_row (a : Sections R.space ⊤) (b : Fin n → Sections R.space ⊤) :
    row (R := R) a b (Fin.last n) = a := by simp [row]

theorem first_row (a : Sections R.space ⊤) (b : Fin n → Sections R.space ⊤) (j : Fin n) :
    row (R := R) a b j.castSucc = b j := by simp [row]

theorem local_ratio (h : IsComplexSpace R) (f : R ⟶ model D) (hx : f.val.base x = p)
    (i : Fin (n+1)) (b : Fin n → Sections R.space ⊤)
    (he : ∀ j, pull f (offset p (i.succAbove j)) = pull f (offset p i) * b j) :
    Descent.LocalLift (centered p).morphism f x := by
  let t := row (R := R) (pull f (offset p i)) b
  have ht : tuple (R := R) t x ∈ window p i := by
    apply contains
    unfold tuple t
    rw [last_row,value_pull,value_offset,hx,sub_self]
    rfl
  obtain ⟨L,u,v,hu,hx',hv⟩ := Descent.local_tuple h t x ht
  have hv' (j : Fin (n+1)) : pull v (axis (window p i) j) = pull u (t j) := hv j
  refine ⟨L,u,v ≫ enter p i,hu,hx',?_⟩
  rw [Category.assoc]
  apply offset_ext (space_out u h) p
  intro k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl|⟨j,rfl⟩
  · rw [pull_comp,lead,hv',pull_comp]
    exact congrArg (pull u) (last_row (R := R) _ _)
  rw [pull_comp,other,map_mul,hv',hv',pull_comp,he,map_mul]
  unfold t
  rw [last_row,first_row]

theorem local_at_center (h : IsComplexSpace R) (f : R ⟶ model D) (hx : f.val.base x = p)
    (hi : Modules.Invertible (extendIdeal f (vanishing (model D) {p})).asModule) :
    Descent.LocalLift (centered p).morphism f x := by
  obtain ⟨U,hu,i,b,he⟩ := ratios f hx hi
  let u := inclusion R U
  let z : (R.restrict U).space := ⟨x,hu⟩
  obtain ⟨L,w,v,hw,⟨t,ht⟩,hv⟩ := local_ratio (x := z)
    (space_out u h) (u ≫ f) hx i b he
  exact ⟨L,w ≫ u,v,comp_open w u,⟨t,congrArg u.val.base ht⟩,
    hv.trans (Category.assoc _ _ _).symm⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates
