module

public import Oka.StalkQuotient
public import Oka.TopCochains

/-! Top degree base change by a finitely generated ideal on stalks, with no flatness or finiteness assumption on higher direct images. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AtPoint
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
open Cech SiteSections
variable {M N L : SheafOfModules.{0} A.R}
variable (g : Map A B f) (C : PairCover A f p) {n q : ℕ}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]
open Montel
variable (b : Atlas B) (hM : Coherent A.R M)
variable {P Q T : SheafOfModules.{0} B.R}


section
omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]

theorem top_forward (e : C.s.card ≤ q+1) (l : List B.Global)
    (E : Calc g C M q P) (D : Calc g C (upstairs g l M) q Q)
    (x : Tm g C M (q+1)) (hx : morph p (Cuts.toMod P l) (topMap g C e E x) = 0) :
    topMap g C e D (send g C (reduce g l M) _ x) = 0 := by
  let v := (topMap g C e D).comp (send g C (reduce g l M) (q+1))
  obtain ⟨w,hw⟩ := factor_surj _ v (topMap_onto g C e E) (by
    intro t ht
    obtain ⟨y,rfl⟩ := (topMap_zero g C e E t).mp ht
    exact (topMap_zero g C e D _).mpr ⟨_,commute g C _ y⟩)
  suffices w (topMap g C e E x) = 0 by rwa [hw] at this
  apply mod_zero _ _ _ _ hx
  intro z hz y
  obtain ⟨a,rfl⟩ := topMap_onto g C e E y
  have h : Cuts.multiply M (scalar g z) ≫ reduce g l M = 0 :=
    Cuts.kills _ (List.mem_map_of_mem hz)
  rw [← topMap_mul,hw]
  exact (congrArg (topMap g C e D) (send_zero g C h a)).trans (map_zero _)

end

include b hM in
theorem top_backward (e : C.s.card ≤ q+1) (l : List B.Global)
    (E : Calc g C M q P) (D : Calc g C (upstairs g l M) q Q)
    (x : Tm g C M (q+1)) (hx : topMap g C e D (send g C (reduce g l M) _ x) = 0) :
    morph p (Cuts.toMod P l) (topMap g C e E x) = 0 := by
  obtain ⟨y,hy⟩ := (topMap_zero g C e D _).mp hx
  have hb : ∃ t, send g C (reduce g l M) _ (diff g C M q t) = send g C (reduce g l M) _ x := by
    cases q with
    | zero => exact ⟨0,by rw [map_zero,map_zero,← hy,diff_zero]⟩
    | succ n =>
      obtain ⟨t,rfl⟩ := send_onto g C b (reduce g l M) hM (Cuts.coherent hM _) n y
      exact ⟨t,(commute g C _ t).symm.trans hy⟩
  obtain ⟨t,ht⟩ := hb
  have hw := reduce_zero g C b hM e E l (Cuts.toMod P l) (fun _ hz => Cuts.kills _ hz)
    (x - diff g C M q t) (by rw [map_sub,ht,sub_self])
  rwa [map_sub,(topMap_zero g C e E _).mpr ⟨t,rfl⟩,sub_zero] at hw

include b hM in
theorem top_change (e : C.s.card ≤ q+1) (l : List B.Global)
    (E : Calc g C M q P) (D : Calc g C (upstairs g l M) q Q) :
    ∃ i : G (Cuts.modList P l) p ≃ₗ[K B] G Q p, ∀ x,
      i (morph p (Cuts.toMod P l) (topMap g C e E x)) =
        topMap g C e D (send g C (reduce g l M) _ x) := by
  let u := (morph p (Cuts.toMod P l)).comp (topMap g C e E)
  let v := (topMap g C e D).comp (send g C (reduce g l M) (q+1))
  exact by_ker u v ((onto p _).comp (topMap_onto g C e E))
    ((topMap_onto g C e D).comp (send_onto g C b (reduce g l M) hM (Cuts.coherent hM _) q))
    (fun x => ⟨top_forward g C e l E D x,top_backward g C b hM e l E D x⟩)

end Oka.Grauert.AtPoint
