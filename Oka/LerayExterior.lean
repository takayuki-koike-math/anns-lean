module

public import Oka.LerayReduction

/-! A proper map with the direct image structure sheaf and connected fibres is biholomorphic over any open set of finite fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Leray
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {Z E K : Set X} {L : Set Y} {I : Type}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M : SheafOfModules.{0} R}

open Locality SteinFactor

theorem finite_single [T2Space X] {p : Y} (h : IsConnected (Fiber f p))
    (he : (Fiber f p).Finite) (x y : X) (hx : f x = p) (hy : f y = p) : x = y := by
  have : Finite (Fiber f p) := he.to_subtype
  have : ConnectedSpace (Fiber f p) := isConnected_iff_connectedSpace.mp h
  let z : Fiber f p := ⟨x,hx⟩
  let w : Fiber f p := ⟨y,hy⟩
  have e : z = w := isPreconnected_univ.subsingleton (mem_univ z) (mem_univ w)
  exact congrArg Subtype.val e

theorem exterior [T2Space X] [T2Space Y] [LocallyCompactSpace Y]
    (g : Map A B f) (hf : IsProperMap f) (hu : FullPull A B f)
    (hc : ∀ p, IsConnected (Fiber f p)) (U : Opens Y) (h : ∀ p ∈ U, (Fiber f p).Finite) :
    ∃ e : pre f U ≃ₜ U, Chart (onOpen A (pre f U)) (onOpen B U) e ∧
      ∀ x, (e x).val = f x.val := by
  let u := hu.sub U
  have hi : Function.Injective (part f U) := by
    intro x y e
    exact Subtype.ext (finite_single (hc (f y.val)) (h _ y.property) _ _
      (congrArg Subtype.val e) rfl)
  let d := Equiv.ofBijective (part f U) ⟨hi,u.onto⟩
  have hp := sub_proper hf U
  have hd : Continuous d.symm := (hp.isClosedMap.isQuotientMap hp.continuous u.onto).continuous_iff.mpr
    (show Continuous (d.symm ∘ d) by rw [d.symm_comp_self]; exact continuous_id)
  let e : pre f U ≃ₜ U := ⟨d,hp.continuous,hd⟩
  have l : part f U ≫ hom e.symm = 𝟙 _ := by ext1 x; exact e.symm_apply_apply x
  have v : Map (onOpen A (pre f U)) (onOpen A (pre f U)) (part f U ≫ hom e.symm) := by
    rw [l]
    exact Map.id _
  exact ⟨e,biholomorphic (e := e) (sub_map g U) (u.descend _ v),fun _ => rfl⟩
end Oka.Grauert.Leray
