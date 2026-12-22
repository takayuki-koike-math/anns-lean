module

public import ANNS.ChapterIII.StalkCoherenceCriterion

/-! # ANNS IV.2.14. Sections represented on a neighbourhood of a subset -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false


open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry
open Coherence QuotientCoherence

namespace Near
variable {R : LocRingSpC} {K L M : Set R.space} {U V W : Opens R.space} {x : R.space}

abbrev Family (R : LocRingSpC) (K : Set R.space) :=
  ∀ y : K, LocalRing R y.val

def Represented (f : Family R K) : Prop :=
  ∃ (U : Opens R.space) (i : K ⊆ (U : Set R.space)) (s : Ringed.Sections R.space U),
    ∀ y (hy : y ∈ K), f ⟨y,hy⟩ = germAt R (i hy) s

def ring (R : LocRingSpC) (K : Set R.space) : Subring (Family R K) where
  carrier := {f | Represented f}
  zero_mem' := ⟨⊤,fun _ _ => trivial,0,fun _ _ => (map_zero (germAt R _)).symm⟩
  one_mem' := ⟨⊤,fun _ _ => trivial,1,fun _ _ => (map_one (germAt R _)).symm⟩
  add_mem' := by
    rintro f g ⟨U,i,s,a⟩ ⟨V,j,t,b⟩
    let l : U ⊓ V ≤ U := inf_le_left
    let r : U ⊓ V ≤ V := inf_le_right
    refine ⟨U ⊓ V,fun _ h => ⟨i h,j h⟩,R.space.presheaf.map (homOfLE l).op s +
      R.space.presheaf.map (homOfLE r).op t,fun y hy => ?_⟩
    rw [Pi.add_apply,a y hy,b y hy,map_add,germAt_res,germAt_res]
  mul_mem' := by
    rintro f g ⟨U,i,s,a⟩ ⟨V,j,t,b⟩
    let l : U ⊓ V ≤ U := inf_le_left
    let r : U ⊓ V ≤ V := inf_le_right
    refine ⟨U ⊓ V,fun _ h => ⟨i h,j h⟩,R.space.presheaf.map (homOfLE l).op s *
      R.space.presheaf.map (homOfLE r).op t,fun y hy => ?_⟩
    rw [Pi.mul_apply,a y hy,b y hy,map_mul,germAt_res,germAt_res]
  neg_mem' := by
    rintro f ⟨U,i,s,a⟩
    refine ⟨U,i,-s,fun y hy => ?_⟩
    rw [Pi.neg_apply,a y hy,map_neg]

abbrev Sec (R : LocRingSpC) (K : Set R.space) := ↥(ring R K)

def ev (hx : x ∈ K) : Sec R K →+* LocalRing R x :=
  (Pi.evalRingHom _ ⟨x,hx⟩).comp (ring R K).subtype

theorem ext {s t : Sec R K} (h : ∀ y (hy : y ∈ K), ev hy s = ev hy t) : s = t :=
  Subtype.ext (funext fun p => h p.val p.property)

def ofOpen (i : K ⊆ (U : Set R.space)) :
    Ringed.Sections R.space U →+* Sec R K where
  toFun s := ⟨fun p => germAt R (i p.property) s,⟨U,i,s,fun _ _ => rfl⟩⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero (germAt R _))
  map_one' := Subtype.ext (funext fun _ => map_one (germAt R _))
  map_add' _ _ := Subtype.ext (funext fun _ => map_add (germAt R _) _ _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul (germAt R _) _ _)

theorem ev_open (i : K ⊆ (U : Set R.space)) (hx : x ∈ K) (s : Ringed.Sections R.space U) :
    ev hx (ofOpen i s) = germAt R (i hx) s := rfl

theorem rep (s : Sec R K) :
    ∃ (U : Opens R.space) (i : K ⊆ (U : Set R.space)) (a : Ringed.Sections R.space U),
      ofOpen i a = s := by
  obtain ⟨U,i,a,e⟩ := s.property
  exact ⟨U,i,a,ext fun y hy => (e y hy).symm⟩

def restrict (i : K ⊆ L) : Sec R L →+* Sec R K where
  toFun s := ⟨fun p => ev (i p.property) s,by
    obtain ⟨U,j,t,h⟩ := s.property
    exact ⟨U,i.trans j,t,fun _ hy => h _ (i hy)⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem ev_restrict (i : K ⊆ L) (hx : x ∈ K) (s : Sec R L) :
    ev hx (restrict i s) = ev (i hx) s := rfl

theorem restrict_open (i : K ⊆ L) (j : L ⊆ (U : Set R.space))
    (s : Ringed.Sections R.space U) : restrict i (ofOpen j s) = ofOpen (i.trans j) s := rfl

theorem restrict_res (j : K ⊆ (V : Set R.space)) (i : V ≤ U)
    (s : Ringed.Sections R.space U) :
    ofOpen j (R.space.presheaf.map (homOfLE i).op s) =
      ofOpen (Set.Subset.trans j i) s :=
  ext fun _ hy => germAt_res i (j hy) s

end Near

end ANNS.ChapterIV.SteinLimit
