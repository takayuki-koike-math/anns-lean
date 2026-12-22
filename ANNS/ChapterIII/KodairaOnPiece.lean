module

public import ANNS.ChapterIII.KodairaDiscrete

/-! # ANNS III.2.136. Interpolation on pieces and across distinct components -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open Hodge
variable {L L' : HolBundle.Object A 1}
  {M M' : HolBundle.Object (A.openAtlas U) 1} {y : U} {D : Opens U}

theorem inFrame_add (L : HolBundle.Object A 1) (e : L.data.Frame T)
    (t u : sec L.sheaf ⊤) (x : X) :
    inFrame L e (t+u) x = inFrame L e t x + inFrame L e u x :=
  congrFun (map_add (e.read x) (sectionAt L t x) (sectionAt L u x)) 0

/-- The two restriction maps for points within one stratum, plus extension with
prescribed value and zero off that stratum. -/
structure OnPiece (L : HolBundle.Object A 1) (U : Opens X) : Prop where
  pair : ∀ {x y : X} {V T : Opens X},x ∈ U → y ∈ U → x ≠ y →
    ∀ (e : L.data.Frame T) (f : L.data.Frame V) (hx : x ∈ T) (hy : y ∈ V),
      Function.Surjective (fun t : sec L.sheaf ⊤ => (value L e hx t,value L f hy t))
  jet : ∀ {x : X} {T : Opens X},x ∈ U → ∀ (e : L.data.Frame T) (hx : x ∈ T),
    Function.Surjective (fun t : sec L.sheaf ⊤ =>
      Ideal.Quotient.mk (maximal A x ^ 2) (coefficient L e hx t 0))
  single : ∀ {x : X} {T : Opens X},x ∈ U → ∀ (e : L.data.Frame T) (hx : x ∈ T) (c : ℂ),
    ∃ t : sec L.sheaf ⊤,value L e hx t = c ∧ ∀ z ∉ U,sectionAt L t z = 0

theorem AlongOpen.onPiece (a : AlongOpen L M) (hu : IsClosed (U : Set X))
    (h : Interpolates M) : OnPiece L U where
  pair := by
    intro x y V T hx hy hn e f ht hv w
    let p : U := ⟨x,hx⟩
    let q : U := ⟨y,hy⟩
    have hp : p ∈ AlongOpen.window U T := ht
    have hq : q ∈ AlongOpen.window U V := hv
    obtain ⟨t,he⟩ := h.pair (show p ≠ q from fun eq => hn (congrArg Subtype.val eq))
      (a.frame e) (a.frame f) hp hq w
    refine ⟨a.liftSection hu t,Eq.trans ?_ he⟩
    exact Prod.ext ((value_eq L e ht _).trans ((a.lift_read hu e t (y:=p) ht).trans
      (value_eq M _ hp _).symm)) ((value_eq L f hv _).trans ((a.lift_read hu f t (y:=q) hv).trans
      (value_eq M _ hq _).symm))
  jet := by
    intro x T hx e ht w
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨t,ht'⟩ := a.lift_jet hu h e (y:=⟨x,hx⟩) ht z
    exact ⟨t,Ideal.Quotient.eq.mpr ht'⟩
  single := by
    intro x T hx e ht c
    let p : U := ⟨x,hx⟩
    have hp : p ∈ AlongOpen.window U T := ht
    obtain ⟨t,ht'⟩ := value_surj h (a.frame e) hp c
    exact ⟨a.liftSection hu t,(value_eq L e ht _).trans ((a.lift_read hu e t (y:=p) ht).trans
      ((value_eq M _ hp _).symm.trans ht')),fun _ hz => a.lift_off hu t hz⟩

theorem from_pieces (h : ∀ x : X,OnPiece L (Kodaira.piece A (A.dim x))) : Interpolates L where
  jet := fun {x} _ => (h x).jet (x:=x) rfl
  pair := by
    intro x y V T hne e f hx hy
    by_cases he : A.dim y = A.dim x
    · exact (h x).pair rfl he hne e f hx hy
    rintro ⟨a,b⟩
    obtain ⟨s,ha,hs⟩ := (h x).single rfl e hx a
    obtain ⟨t,hb,ht⟩ := (h y).single rfl f hy b
    rw [value_eq] at ha hb
    refine ⟨s+t,Prod.ext ?_ ?_⟩
    · change value L e hx _ = a
      rw [value_eq,inFrame_add,ha,inFrame,ht x (Ne.symm he),map_zero,Pi.zero_apply,add_zero]
    · change value L f hy _ = b
      rw [value_eq,inFrame_add,hb,inFrame,hs y he,map_zero,Pi.zero_apply,zero_add]

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
