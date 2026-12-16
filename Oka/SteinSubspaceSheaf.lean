module

public import Oka.SteinRestrictions
public import Oka.SteinExtension

/-! The reduced structure sheaf induced on a subset by locally restricting ambient sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {S : Set X}
variable {Y Z : Opens S}


namespace Induced

def pre (A : Functions X) (S : Set X) : TopCat.PrelocalPredicate (X := TopCat.of S)
    (fun _ => ℂ) where
  pred {Y} s := ∃ (U : Opens X) (h : ∀ x : Y, x.val.val ∈ U) (a : Coeff A.R U),
    ∀ x : Y, A.ev ⟨x.val.val,h x⟩ a = s x
  res i _ hs := by
    obtain ⟨U,h,a,he⟩ := hs
    exact ⟨U,fun x => h ⟨x.val,i.le x.property⟩,a,fun x => he ⟨x.val,i.le x.property⟩⟩

def algebra (A : Functions X) (S : Set X) (Y : Opens S) : Subring (Y → ℂ) where
  carrier := {s | (pre A S).sheafify.pred (U := Y) s}
  zero_mem' := TopCat.PrelocalPredicate.sheafifyOf (P := pre A S)
    ⟨⊤,fun _ => trivial,0,fun x => map_zero (A.ev ⟨_,trivial⟩)⟩
  one_mem' := TopCat.PrelocalPredicate.sheafifyOf (P := pre A S)
    ⟨⊤,fun _ => trivial,1,fun x => map_one (A.ev ⟨_,trivial⟩)⟩
  add_mem' := by
    intro s t hs ht
    apply (pre A S).sheafify_inductionOn₂' (pre A S) (pre A S) (fun a b => a+b) ?_ hs ht
    rintro Y Z s t ⟨U,i,a,ha⟩ ⟨W,j,b,hb⟩
    let l (x : ↥(Y ⊓ Z)) : Y := ⟨x.val,x.property.1⟩
    let r (x : ↥(Y ⊓ Z)) : Z := ⟨x.val,x.property.2⟩
    refine ⟨U ⊓ W,fun x => ⟨i (l x),j (r x)⟩,ρ A.R inf_le_left a + ρ A.R inf_le_right b,?_⟩
    intro x
    rw [map_add,A.res,A.res]
    exact congrArg₂ (·+·) (ha (l x)) (hb (r x))
  mul_mem' := by
    intro s t hs ht
    apply (pre A S).sheafify_inductionOn₂' (pre A S) (pre A S) (fun a b => a*b) ?_ hs ht
    rintro Y Z s t ⟨U,i,a,ha⟩ ⟨W,j,b,hb⟩
    let l (x : ↥(Y ⊓ Z)) : Y := ⟨x.val,x.property.1⟩
    let r (x : ↥(Y ⊓ Z)) : Z := ⟨x.val,x.property.2⟩
    refine ⟨U ⊓ W,fun x => ⟨i (l x),j (r x)⟩,ρ A.R inf_le_left a * ρ A.R inf_le_right b,?_⟩
    intro x
    rw [map_mul,A.res,A.res]
    exact congrArg₂ (·*·) (ha (l x)) (hb (r x))
  neg_mem' := by
    intro s hs
    apply (pre A S).sheafify_inductionOn' (fun a => -a) ?_ hs
    rintro Y a ⟨U,i,b,hb⟩
    exact ⟨U,i,-b,fun x => (map_neg (A.ev ⟨_,i x⟩) b).trans (congrArg Neg.neg (hb x))⟩

def res (A : Functions X) (i : Z ⟶ Y) : algebra A S Y →+* algebra A S Z where
  toFun s := ⟨fun x => s.val ⟨x.val,i.le x.property⟩,
    (pre A S).sheafify.res i s.val s.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def presheaf (A : Functions X) (S : Set X) : (Opens S)ᵒᵖ ⥤ RingCat where
  obj U := RingCat.of (algebra A S U.unop)
  map i := RingCat.ofHom (res A i.unop)
  map_id _ := by ext a p; rfl
  map_comp _ _ := by ext a p; rfl

def sheaf (A : Functions X) (S : Set X) : TopCat.Sheaf RingCat (TopCat.of S) :=
  ⟨presheaf A S,by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget RingCat)
      (X := TopCat.of S) (presheaf A S)).mpr
    exact (TopCat.subsheafToTypes (pre A S).sheafify).property⟩

def ev (A : Functions X) (x : Y) : Coeff (sheaf A S) Y →+* ℂ where
  toFun s := (show algebra A S Y from s).val x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem rep (s : Coeff (sheaf A S) Y) (p : S) (hp : p ∈ Y) :
    ∃ (Z : Opens S) (i : Z ≤ Y), p ∈ Z ∧
      ∃ (U : Opens X) (k : ∀ x : Z, x.val.val ∈ U) (a : Coeff A.R U),
      ∀ x : Z, A.ev ⟨x.val.val,k x⟩ a = ev A ⟨x.val,i x.property⟩ s := by
  obtain ⟨Z,hz,i,U,k,a,he⟩ := (show algebra A S Y from s).property ⟨p,hp⟩
  exact ⟨Z,i.le,hz,U,k,a,he⟩

end Induced


def Functions.induced (A : Functions X) (S : Set X) : Functions S where
  R := Induced.sheaf A S
  ev := fun x => Induced.ev A x
  res := fun _ _ _ => rfl
  ext := by
    intro Y s t h
    change (show Induced.algebra A S Y from s) = (show Induced.algebra A S Y from t)
    exact Subtype.ext (funext h)
  cont := by
    intro Y s
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨Z,i,hz,U,k,a,ha⟩ := Induced.rep (A := A) (Y := Y) s x x.property
    let L := {y : Y | y.val ∈ Z}
    have h : ContinuousOn (fun y : Y => Induced.ev A y s) L := by
      rw [continuousOn_iff_continuous_domRestrict]
      have he : L.domRestrict (fun y : Y => Induced.ev A y s) =
          (fun y : L => A.ev ⟨y.val.val.val,k ⟨y.val.val,y.property⟩⟩ a) :=
        funext (fun y => (ha ⟨y.val.val,y.property⟩).symm)
      rw [he]
      exact (A.cont a).comp ((continuous_subtypeVal.comp
        (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _)
    exact h.continuousAt ((Z.isOpen.preimage continuous_subtypeVal).mem_nhds hz)

theorem Functions.restrict_to (A : Functions X) (S : Set X) (s : A.Global) :
    ∃ b : (A.induced S).Global, ∀ y : S, (A.induced S).val b y = A.val s y := by
  let b : Induced.algebra A S ⊤ := ⟨fun y => A.val s y.val,
    TopCat.PrelocalPredicate.sheafifyOf (P := Induced.pre A S)
      ⟨⊤,fun _ => trivial,s,fun _ => rfl⟩⟩
  exact ⟨b,fun _ => rfl⟩

theorem Induced.regular (s : (A.induced S).Global) :
    Regular A S ((A.induced S).val s) := by
  intro x
  obtain ⟨Z,i,hz,U,k,a,ha⟩ := Induced.rep (A := A) (Y := ⊤) s x trivial
  obtain ⟨V,hv,he⟩ := isOpen_induced_iff.mp Z.isOpen
  have hsub : ∀ y : S, y.val ∈ V ↔ y ∈ Z := fun y =>
    show y ∈ Subtype.val ⁻¹' V ↔ _ from by rw [he]; rfl
  let W : Opens X := U ⊓ ⟨V,hv⟩
  refine ⟨W,⟨k ⟨x,hz⟩,(hsub x).mpr hz⟩,ρ A.R inf_le_left a,?_⟩
  intro y hy
  rw [A.res]
  exact ha ⟨⟨y,hy⟩,(hsub _).mp y.property.2⟩

theorem IsStein.induced_lift [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]
    (H : IsStein A) (h : AnalyticSubset A S) (s : (A.induced S).Global) :
    ∃ a : A.Global, ∀ x : S, A.val a x = (A.induced S).val s x :=
  H.extend h (Induced.regular s)

end Oka.Stein
