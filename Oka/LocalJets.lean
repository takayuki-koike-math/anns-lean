module

public import Oka.LocalGrauert

/-! Local coordinates, arbitrary infinitesimal neighbourhoods and top base change around every base point, including singular points of the base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Stein.Open Montel
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {M : SheafOfModules.{0} A.R}
open Locality
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y]
variable (g : Map A B f) (sm : Smooth A) (a : Atlas A) (b : Atlas B)
variable (hf : IsProperMap f) (hM : Coherent A.R M)


section
omit [T2Space Y] [LocallyCompactSpace Y]

def Cuts.modIso {F G : SheafOfModules.{0} B.R} (e : F ≅ G) :
    (l : List B.Global) → Cuts.modList F l ≅ Cuts.modList G l
  | [] => e
  | z::l =>
    let i := modIso e l
    cokernel.mapIso (Cuts.multiply _ z) (Cuts.multiply _ z) i i (Cuts.natural z i.hom)

include b in
theorem centred (p : Y) (hp : p ∈ W) :
    ∃ (U : Opens Y) (_ : U ≤ W) (_ : p ∈ U) (I : Type) (_ : Fintype I)
      (s : I → (onOpen B U).Global), SteinOpen B U ∧
        (∀ y : U, (∀ i, (onOpen B U).val (s i) y = 0) ↔ y.val = p) ∧
        Set.InjOn ((onOpen B U).tuple s) univ := by
  obtain ⟨V,k,hv,h⟩ := b p W hp
  let x : V := ⟨p,hv⟩
  obtain ⟨I,fI,t,D,hd,hc⟩ := IsStein.coordinates h x
  obtain ⟨U,j,hu,hU⟩ := b p (up V D) ((up_mem V x).mpr hd)
  let r := j.trans (up_le V)
  let u : U → V := Set.inclusion r
  have he (y : U) : u y ∈ D := (up_mem V _).mp (j y.property)
  obtain ⟨w,hw⟩ := (chart_of_le B r).tuple t
  let z := (onOpen B V).tuple t x
  choose s hs using fun i => IsStein.calculus hU w ⊤ (fun a => a i - z i)
    (fun _ _ => ((ContinuousLinearMap.proj i : (I → ℂ) →L[ℂ] ℂ).analyticAt _).sub analyticAt_const)
  have eq (y : U) (i : I) : (onOpen B U).val (s i) y = (onOpen B V).tuple t (u y) i - z i := by
    rw [show (onOpen B U).val (s i) y = _ from hs i ⟨y,trivial⟩,hw]
    rfl
  refine ⟨U,r.trans k,hu,I,fI,s,hU,?_,?_⟩
  · intro y
    simp only [eq,sub_eq_zero]
    exact ⟨fun e => congrArg Subtype.val (hc.inj (he y) hd (funext e)),
      fun e i => by rw [show u y = x from Subtype.ext e]⟩
  · intro y _ y' _ e
    apply (Set.inclusion_injective r)
    apply hc.inj (he y) (he y')
    funext i
    have h' : (onOpen B U).val (s i) y = (onOpen B U).val (s i) y' := congrFun e i
    rwa [eq,eq,sub_left_inj] at h'

end

include sm a b hf hM in
theorem near_jets (hs : SteinOpen B U) {I : Type} [Fintype I] (s : I → (onOpen B U).Global)
    (hz : {y | ∀ i, (onOpen B U).val (s i) y = 0}.Finite) (q k : ℕ) :
    Coherent (ring U B.R) (imageModule (sub_map g U) q
      (Cuts.jet (restrict (pre f U) M) (pulled (sub_map g U) s) k)) := by
  let _ := (pre f U).isOpen.locallyCompactSpace
  exact proper_jets (sub_map g U) (sub_smooth sm _) (sub_atlas a _)
    (sub_atlas b _) (IsStein.calculus hs) (sub_proper hf U) (Open.coherent _ hM) s hz k q

include sm a b hf hM in
theorem near_top_jets (hs : SteinOpen B U) {I : Type} [Fintype I] (s : I → (onOpen B U).Global)
    (y : U) (hz : ∀ x : U, (∀ i, (onOpen B U).val (s i) x = 0) → x = y)
    (C : PairCover (onOpen A (pre f U)) (part f U) y) (q k : ℕ) (hc : C.s.card ≤ q+1) :
    Coherent (ring U B.R) (Cuts.jet (restrict U (imageModule g q M)) s k) := by
  let _ := (pre f U).isOpen.locallyCompactSpace
  apply coherent_via_iso (Cuts.modIso (B := onOpen B U) (open_base_change g.ringMap U M q)
    (Cuts.words s k))
  exact proper_top_jets (sub_map g U) (sub_atlas b _) (Open.coherent _ hM)
    (sub_smooth sm _) (sub_atlas a _) (IsStein.calculus hs) (sub_proper hf U)
    s ((finite_singleton y).subset (fun x hx => hz x hx))
    (fun x hx => by obtain rfl := hz x hx; exact ⟨C,hc⟩) k

include sm a b hf in
/-- The same open, centred functions and finite cover work for every order, every
degree and every coherent module. Only the last assertion needs a degree bound. -/
theorem proper_local_jets (p : Y) (hp : p ∈ W) :
    ∃ (U : Opens Y) (_ : U ≤ W) (h : p ∈ U) (I : Type) (_ : Fintype I)
      (s : I → (onOpen B U).Global)
      (C : PairCover (onOpen A (pre f U)) (part f U) (⟨p,h⟩ : U)),
      SteinOpen B U ∧ (∀ y : U, (∀ i, (onOpen B U).val (s i) y = 0) ↔ y.val = p) ∧
      Set.InjOn ((onOpen B U).tuple s) univ ∧
      ∀ {L : SheafOfModules.{0} A.R}, Coherent A.R L → ∀ q k : ℕ,
        Coherent (ring U B.R) (imageModule (sub_map g U) q
          (Cuts.jet (restrict (pre f U) L) (pulled (sub_map g U) s) k)) ∧
        (C.s.card ≤ q+1 →
          Coherent (ring U B.R) (Cuts.jet (restrict U (imageModule g q L)) s k)) := by
  obtain ⟨U,i,h,I,fi,s,hs,hz,hi⟩ := centred b p hp
  let _ := (pre f U).isOpen.locallyCompactSpace
  let y : U := ⟨p,h⟩
  obtain ⟨C⟩ := pairCover (sub_atlas a _) (sub_proper hf U) y
  have e (x : U) (hx : ∀ j, (onOpen B U).val (s j) x = 0) : x = y :=
    Subtype.ext ((hz x).mp hx)
  refine ⟨U,i,h,I,fi,s,C,hs,hz,hi,?_⟩
  intro L hl q k
  exact ⟨near_jets g sm a b hf hl hs s ((finite_singleton y).subset (fun x hx => e x hx)) q k,
    near_top_jets g sm a b hf hl hs s y e C q k⟩

end Oka.Grauert
