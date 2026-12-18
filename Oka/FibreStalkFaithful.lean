module

public import Oka.FibreStalkNatural
public import Oka.DerivedPush

/-! The direct image along a finite map is faithful and detects monomorphisms, epimorphisms and isomorphisms of arbitrary modules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreStalk
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf ComplexStalk
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (c : ℂ →+* Coeff S ⊤) (d : ℂ →+* Coeff R ⊤)
variable (hd : (pull σ ⊤).comp c = d)
variable [T2Space X] (h : FiniteOver f)

include hd h

theorem faithful : (direct σ).Faithful where
  map_injective := by
    intro M N u v e
    have w (x : X) (s : G d M x) : morph d x u s = morph d x v s := by
      let z : Fiber f (f x) := ⟨x,rfl⟩
      obtain ⟨t,ht⟩ := surjective σ c d M hd h (f x)
        (Pi.single z (show G d M z.val from s))
      have l : toFibre σ c d M hd (f x) t z = s := (congrFun ht z).trans (Pi.single_eq_same z _)
      exact (congrArg (morph d x u) l.symm).trans ((natural σ c d M hd u _ t z).symm.trans
        (by rw [e,natural]; exact congrArg (morph d x v) l))
    ext U s
    have a (x : U.unop) : germ d N x.property (action u U.unop s) =
        germ d N x.property (action v U.unop s) := by
      rw [← morph_germ,← morph_germ,w]
    choose V hx i _ r using fun x => ComplexStalk.common (a x)
    exact local_eq N i (fun x hx' => ⟨⟨x,hx'⟩,hx _⟩) _ _ r

variable {M N : SheafOfModules.{0} R} (u : M ⟶ N)

theorem push_mono : Mono ((direct σ).map u) ↔ Mono u := by
  let _ := faithful σ c d hd h
  let _ := preserves_homology σ h
  constructor
  · intro a
    constructor
    intro L v w l
    apply (direct σ).map_injective
    rw [← cancel_mono ((direct σ).map u),← Functor.map_comp,← Functor.map_comp,l]
  intro a
  let _ := Functor.preservesFiniteLimits_of_preservesHomology (direct σ)
  exact (direct σ).map_mono u

theorem push_epi : Epi ((direct σ).map u) ↔ Epi u := by
  let _ := faithful σ c d hd h
  let _ := preserves_homology σ h
  constructor
  · intro a
    constructor
    intro L v w l
    apply (direct σ).map_injective
    rw [← cancel_epi ((direct σ).map u),← Functor.map_comp,← Functor.map_comp,l]
  intro a
  let _ := Functor.preservesFiniteColimits_of_preservesHomology (direct σ)
  exact (direct σ).map_epi u

theorem push_iso : IsIso ((direct σ).map u) ↔ IsIso u := by
  constructor
  · intro e
    let _ := (push_mono σ c d hd h u).mp inferInstance
    let _ := (push_epi σ c d hd h u).mp inferInstance
    exact isIso_of_mono_of_epi u
  intro h
  infer_instance
end Oka.Grauert.FibreStalk
