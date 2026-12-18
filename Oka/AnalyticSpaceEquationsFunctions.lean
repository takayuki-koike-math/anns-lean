module

public import Oka.AnalyticSpaceEquationsLocal

/-! Global sections on an open affine coordinate domain are exactly holomorphic functions in the sense of AnalyticOnNhd. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Coordinates
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence SteinFactor
variable {W X Y Z : AnalyticSpace}
variable {I J : Type} [Fintype I] [Fintype J]
variable (V : Opens (space I))

def domain : Opens (I → ℂ) :=
  ⟨{z | point z ∈ V},V.isOpen.preimage (continuous_id.subtype_mk (fun _ => trivial))⟩

def affineOpen (U : Opens (I → ℂ)) : Opens (space I) :=
  ⟨{x | x.val ∈ U},U.isOpen.preimage continuous_subtypeVal⟩

theorem affine_domain : affineOpen (domain V) = V := by
  ext x
  exact Iff.rfl

theorem domain_affine (U : Opens (I → ℂ)) : domain (affineOpen U) = U := by
  ext x
  exact Iff.rfl

theorem of_function {w : (I → ℂ) → ℂ} (h : AnalyticOnNhd ℂ w (domain V)) :
    ∃ s : Coeff (OpenPart.space V).R ⊤,
    ∀ x : V, (OpenPart.space V).A.val s x = w x.val.val := by
  obtain ⟨s,k⟩ := (euclidean I).pull V w (fun x hx => h x.val hx)
  refine ⟨OpenPart.globalSection V le_rfl s,fun x => ?_⟩
  let y : Stein.Open.up V ⊤ := ⟨x.val,(Stein.Open.up_mem V x).mpr trivial⟩
  exact ((O I).res (Stein.Open.up_le V) y s).trans (k x)

def asSection (w : (I → ℂ) → ℂ) (h : AnalyticOnNhd ℂ w (domain V)) :
    Coeff (OpenPart.space V).R ⊤ := (of_function V h).choose

theorem asSection_value (w : (I → ℂ) → ℂ) (h : AnalyticOnNhd ℂ w (domain V)) (x : V) :
    (OpenPart.space V).A.val (asSection V w h) x = w x.val.val :=
  (of_function V h).choose_spec x

def asFunction (s : Coeff (OpenPart.space V).R ⊤) (z : I → ℂ) : ℂ :=
  if h : point z ∈ V then (OpenPart.space V).A.val s ⟨point z,h⟩ else 0

theorem asFunction_value (s : Coeff (OpenPart.space V).R ⊤) (x : V) :
    asFunction V s x.val.val = (OpenPart.space V).A.val s x := dite_eq_left x.property

theorem analytic (s : Coeff (OpenPart.space V).R ⊤) :
    AnalyticOnNhd ℂ (asFunction V s) (domain V) := by
  intro z hz
  let x : V := ⟨point z,hz⟩
  obtain ⟨w,h,e⟩ := (euclidean I).localRep (point z) (Stein.Open.up V ⊤)
    ((Stein.Open.up_mem V x).mpr trivial) s
  have q : Continuous (point (I := I)) := continuous_id.subtype_mk (fun _ => trivial)
  apply h.congr
  filter_upwards [(q.tendsto z).eventually e,(domain V).isOpen.mem_nhds hz] with t l m
  let y : V := ⟨point t,m⟩
  exact (l ((Stein.Open.up_mem V y).mpr trivial)).symm.trans (asFunction_value V s y).symm

theorem recover (s : Coeff (OpenPart.space V).R ⊤) :
    asSection V (asFunction V s) (analytic V s) = s := by
  apply (OpenPart.space V).A.ext
  intro p
  exact (asSection_value V _ _ p.val).trans (asFunction_value V s p.val)
end Oka.Grauert.AnalyticSpace.Coordinates
