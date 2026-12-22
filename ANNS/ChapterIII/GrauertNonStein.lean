module

public import ANNS.ChapterIII.GrauertBandFunctions
public import ANNS.ChapterIII.SteinHull

/-! # ANNS III.2.190. A singleton has noncompact holomorphic hull in the open submanifold -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1880000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.GrauertTorus

open ComplexTangent ComplexGeometry Set Filter Function ANNS
open scoped Topology ContDiff
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
variable {θ a b c : ℝ}

open ANNS.ChapterII.Ringed AnalyticGeometry

def space (θ a b : ℝ) : LocRingSpC :=
  ((torusAtlas θ).openAtlas (band a b)).object

theorem nonempty (p : a < b) : (band a b : Set T).Nonempty := by
  obtain ⟨t,j⟩ := Set.nonempty_Ioo.mpr p
  exact ⟨leaf 0 t 0,level_in_band j (leaf_zero 0 t 0)⟩

theorem misses_left (j : b ≤ a+1) : Disjoint (band a b : Set T) (level a) := by
  apply Set.disjoint_left.mpr
  intro x hx h
  have he : height a x = a := by
    change x 0 = (a : Circle) at h
    unfold height
    rw [h,AddCircle.equivIco_coe_eq (show a ∈ Ico a (a+1) by simp)]
  exact (ne_of_gt (at_height j hx).1) he

theorem not_compact (p : a < b) (j : b ≤ a+1) : ¬ IsCompact (band a b : Set T) := by
  intro k
  have h : IsClopen (band a b : Set T) := ⟨k.isClosed,(band a b).isOpen⟩
  rcases isClopen_iff.mp h with u|u
  · exact (nonempty p).ne_empty u
  have t : leaf 0 a 0 ∈ band a b := (show leaf 0 a 0 ∈ (band a b : Set T) by rw [u];trivial)
  exact Set.disjoint_left.mp (misses_left j) t (leaf_zero 0 a 0)

theorem constant_values (i : Irrational θ) (p : a < b)
    (s : Sections (space θ a b).space ⊤) :
    ∃ v : ℂ, ∀ x : (space θ a b).space, (space θ a b).value (U:=⊤) ⟨x,trivial⟩ s = v := by
  let A := torusAtlas θ
  let U := band a b
  let B := A.openAtlas U
  let r : B.Ring ⊤ := s
  let f : U → ℂ := Atlas.extend (A:=B) r
  let g : T → ℂ := fun y => if hy : y ∈ U then f ⟨y,hy⟩ else 0
  have j (y : U) : g y = f y := dite_eq_left y.property
  have e : ∀ x ∈ U, A.Good g x := fun x hx =>
    (Atlas.good_open (p:=⟨x,hx⟩) j).mp (Atlas.extend_good r trivial)
  obtain ⟨v,h⟩ := band_constant i p e
  refine ⟨v,fun x => ?_⟩
  change B.object.value (U:=⊤) ⟨x,trivial⟩ r = _
  rw [Atlas.value,← Atlas.extend_eq r]
  exact (j x).symm.trans (h x.val x.property)

theorem point_hull (i : Irrational θ) (p : a < b) (x : (space θ a b).space) :
    HolomorphicHull (space θ a b) {x} = univ := by
  apply Set.eq_univ_of_forall
  intro y s r k
  obtain ⟨v,h⟩ := constant_values i p s
  rw [h,← h x]
  exact k x rfl

theorem not_convex (i : Irrational θ) (p : a < b) (j : b ≤ a+1) :
    ¬ HolomorphicallyConvex (space θ a b) := by
  intro k
  obtain ⟨x,hx⟩ := nonempty p
  have h := k {⟨x,hx⟩} isCompact_singleton
  rw [point_hull i p] at h
  have u : IsCompact (univ : Set (band a b)) := h
  apply not_compact p j
  have h' : IsCompact ((Subtype.val : band a b → T) '' univ) := u.image continuous_subtypeVal
  rw [Set.image_univ] at h'
  have e : range (Subtype.val : band a b → T) = (band a b : Set T) :=
    Set.ext fun x => ⟨by rintro ⟨y,rfl⟩;exact y.property,fun i => ⟨⟨x,i⟩,rfl⟩⟩
  rwa [e] at h'

theorem not_stein (i : Irrational θ) (p : a < b) (j : b ≤ a+1) :
    ¬ SteinSpace (space θ a b) := fun s => not_convex i p j s.1

end ANNS.ChapterIII.GrauertTorus

