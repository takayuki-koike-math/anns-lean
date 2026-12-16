module

public import Oka.GrauertExpansion
public import Mathlib.Analysis.Complex.AbsMax

/-! The degree-zero direct image of the structure sheaf for proper maps with
connected fibres, local analytic parametrizations and local sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
section
open AnalyticSheaf Transfer SiteSections
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {I L K : Type}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {D A B : Opens X} {M N : SheafOfModules.{0} R}

variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)


theorem π_injective (J : InjectiveResolution M) :
    Function.Injective (action (Cech.π σ J 0) U) := by
  intro x y e
  have he : action (Cech.π σ J 0) U (x-y) = 0 := by rw [map_sub,e,sub_self]
  choose V i hv h using fun p : U => (Cech.quotient_zero σ _).mp he p p.property
  apply sub_eq_zero.mp
  apply local_eq _ i (fun p hp => ⟨⟨p,hp⟩,hv ⟨p,hp⟩⟩)
  intro p
  rw [rst_zero]
  exact h p

def zeroth (M : SheafOfModules.{0} R) :
    ((direct σ).rightDerived 0).obj M ≅ push σ M := by
  let J := injectiveResolution M
  have he := epi_of_lifts (Cech.π σ J 0) (fun _ s => Cech.lift_class σ J 0 s)
  have hm : Mono (Cech.π σ J 0) := by
    constructor
    intro W a b e
    ext U x
    apply π_injective σ J (U := U.unop)
    exact congrArg (fun i => action i U.unop x) e
  have hi := isIso_of_mono_of_epi (Cech.π σ J 0)
  exact Cech.iso σ J 0 ≪≫ (asIso (Cech.π σ J 0)).symm

end

open Stein AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}

/-- A local holomorphic section over a neighbourhood of a point. The
holomorphy condition is expressed by pullback of functions along the section. -/
def Sections (A : Functions X) (B : Functions Y) (f : TopCat.of X ⟶ TopCat.of Y) : Prop :=
  ∀ (U : Opens Y) (y : Y), y ∈ U →
    ∃ (V : Opens Y) (_ : V ≤ U) (_ : y ∈ V) (s : V → pre f U),
      (∀ t, f (s t) = t.val) ∧
      ∀ a : Coeff A.R (pre f U), ∃ b : Coeff B.R V, ∀ t, B.ev t b = A.ev (s t) a

/-- The charts may have different dimensions. Only their action on
neighbourhoods and on restrictions of holomorphic functions is used. -/
def FibreCharts (A : Functions X) (f : TopCat.of X ⟶ TopCat.of Y) : Prop :=
  ∀ (y : Y) (x : Fiber f y), ∃ (n : ℕ) (φ : (Fin n → ℂ) → Fiber f y),
    φ 0 = x ∧ 𝓝 x ≤ Filter.map φ (𝓝 0) ∧
    ∀ (V : Opens X) (s : Coeff A.R V) (_hx : x.val ∈ V),
      ∃ g : (Fin n → ℂ) → ℂ, AnalyticAt ℂ g 0 ∧
        ∀ᶠ z in 𝓝 0, ∃ h : (φ z).val ∈ V, g z = A.ev ⟨(φ z).val,h⟩ s

theorem max_const (h : IsProperMap f) (hc : FibreCharts A f)
    (hconn : IsPreconnected (Fiber f p)) (hp : p ∈ U)
    (a : Coeff A.R (pre f U)) (x y : Fiber f p) :
    A.ev (U := pre f U) ⟨x.val,show f x.val ∈ U from by rw [x.property]; exact hp⟩ a =
      A.ev (U := pre f U) ⟨y.val,show f y.val ∈ U from by rw [y.property]; exact hp⟩ a := by
  let _ : CompactSpace (Fiber f p) :=
    isCompact_iff_compactSpace.mp (h.isCompact_preimage (isCompact_singleton (x := p)))
  let _ := isPreconnected_iff_preconnectedSpace.mp hconn
  have hu (x : Fiber f p) : x.val ∈ pre f U := by
    change f x.val ∈ U
    rw [x.property]
    exact hp
  let u : Fiber f p → ℂ := fun x => A.ev (U := pre f U) ⟨x.val,hu x⟩ a
  have hcont : Continuous u :=
    (A.cont a).comp (continuous_subtypeVal.subtype_mk hu)
  obtain ⟨c,_,hm⟩ := isCompact_univ.exists_isMaxOn (f := fun z => ‖u z‖)
    ⟨x,trivial⟩ hcont.norm.continuousOn
  let K := {z | u z = u c}
  have ho : IsOpen K := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    change u z = u c at hz
    obtain ⟨n,φ,e,he,hφ⟩ := hc p z
    obtain ⟨g,hg,eq⟩ := hφ _ a (hu z)
    have hy : ∀ᶠ t in 𝓝 0, g t = u (φ t) := eq.mono fun _ ht => ht.choose_spec
    have h₀ : g 0 = u c := by rw [hy.self_of_nhds,e,hz]
    have hmax : IsLocalMax (norm ∘ g) 0 := by
      filter_upwards [hy] with t ht
      change ‖g t‖ ≤ ‖g 0‖
      rw [ht,h₀]
      exact hm (mem_univ (φ t))
    have hconst := Complex.eventually_eq_of_isLocalMax_norm
      (hg.eventually_analyticAt.mono fun _ t => t.differentiableAt) hmax
    apply he
    change ∀ᶠ t in 𝓝 0, u (φ t) = u c
    filter_upwards [hy,hconst] with t ht ht' using ht.symm.trans (ht'.trans h₀)
  have hK : K = univ :=
    (show IsClopen K from ⟨isClosed_eq hcont continuous_const,ho⟩).eq_univ ⟨c,rfl⟩
  have hh (v) : u v = u c := show v ∈ K by rw [hK]; trivial
  exact (hh x).trans (hh y).symm

variable (g : Map A B f)

def pullUnit : SheafOfModules.unit B.R ⟶ push g.ringMap (SheafOfModules.unit A.R) where
  val := {
    app := fun V => ModuleCat.ofHom (X := (SheafOfModules.unit B.R).val.obj V)
      (Y := (push g.ringMap (SheafOfModules.unit A.R)).val.obj V)
      { toFun := pull g.ringMap V.unop
        map_add' := map_add _
        map_smul' := fun a b => map_mul (pull g.ringMap V.unop) a b }
    naturality := by
      intro V W i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      exact (pull_res g.ringMap i.unop.le s).symm }

theorem pull_injective (hs : Sections A B f) :
    Function.Injective (action (pullUnit g) U) := by
  intro a b e
  apply B.ext
  intro y
  obtain ⟨V,i,hv,s,he,_⟩ := hs U y y.property
  let t : V := ⟨y,hv⟩
  let x := s t
  have h : (⟨f x,x.property⟩ : U) = y := Subtype.ext (he t)
  rw [← h,← g.ev a x,← g.ev b x]
  exact congrArg (A.ev x) e

theorem pull_epi (hs : Sections A B f) (h : IsProperMap f) (hc : FibreCharts A f)
    (hconn : ∀ y, IsPreconnected (Fiber f y)) : Epi (pullUnit g) := by
  apply epi_of_lifts
  intro V a p hp
  let b : Coeff A.R (pre f V) := a
  obtain ⟨W,i,hw,s,he,hb⟩ := hs V p hp
  obtain ⟨t,ht⟩ := hb b
  refine ⟨W,i,hw,t,?_⟩
  change pull g.ringMap W t = ρ A.R (pre_le f i) b
  apply A.ext
  intro x
  let y : W := ⟨f x,x.property⟩
  rw [g.ev,ht,A.res]
  exact max_const h hc (hconn y.val) (i y.property) b
    ⟨(s y).val,he y⟩ ⟨x.val,rfl⟩

def structureIso (hs : Sections A B f) (h : IsProperMap f) (hc : FibreCharts A f)
    (hconn : ∀ y, IsPreconnected (Fiber f y)) :
    ((direct g.ringMap).rightDerived 0).obj (SheafOfModules.unit A.R) ≅ SheafOfModules.unit B.R := by
  have hm : Mono (pullUnit g) := by
    constructor
    intro M u v e
    ext U t
    apply pull_injective g hs (U := U.unop)
    exact congrArg (fun i => action i U.unop t) e
  have he := pull_epi g hs h hc hconn
  have hi := isIso_of_mono_of_epi (pullUnit g)
  exact zeroth g.ringMap _ ≪≫ (asIso (pullUnit g)).symm

theorem structure_coherent [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    (b : Atlas B) (hs : Sections A B f) (h : IsProperMap f) (hc : FibreCharts A f)
    (hconn : ∀ y, IsPreconnected (Fiber f y)) :
    Coherent B.R (((direct g.ringMap).rightDerived 0).obj (SheafOfModules.unit A.R)) :=
  coherent_via_iso (structureIso g hs h hc hconn) b.coherent

end Oka.Grauert
