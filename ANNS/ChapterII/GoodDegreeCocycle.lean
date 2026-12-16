module

public import ANNS.ChapterII.GoodDegreeCoordinates

/-! # ANNS II.3.81. Change of frames on the prescribed cover -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison

open Comparison ANNS.CousinData
open scoped Classical
open Topology Filter unitInterval

universe u

variable {X : TopCat.{u}} {ι κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F]

namespace DegreeOne

namespace Coordinates

variable {a : A (GX X G) V 1} (w : Coordinates a U) (hv : iSup V = ⊤)

def diff (t : Fin 2 → ι) (x : meet U t) : G :=
  let r := (covers hv x.val).choose
  w.ψ (t 1) r ⟨x.val,x.property 1⟩ - w.ψ (t 0) r ⟨x.val,x.property 0⟩

theorem diff_eq (t : Fin 2 → ι) (x : meet U t) (r : κ) (hr : x.val ∈ V r) :
    w.diff hv t x =
      w.ψ (t 1) r ⟨x.val,x.property 1⟩ - w.ψ (t 0) r ⟨x.val,x.property 0⟩ := by
  dsimp only [diff]
  rw [w.change (t 1) (covers hv x.val).choose r ⟨x.val,x.property 1⟩ (covers hv x.val).choose_spec hr,
    w.change (t 0) (covers hv x.val).choose r ⟨x.val,x.property 0⟩ (covers hv x.val).choose_spec hr, add_sub_add_left_eq_sub]

theorem local_coord {W : Opens X} (i : ι) (r : κ) (hi : W ≤ U i)
    (x : W) (hr : x.val ∈ V r) :
    ∀ᶠ y : W in 𝓝 x, w.ψ i r ⟨y.val,hi y.property⟩ = w.ψ i r ⟨x.val,hi x.property⟩ :=
  (show Continuous (fun y : W ↦ (⟨y.val,hi y.property⟩ : U i)) from
    continuous_subtypeVal.subtype_mk _).continuousAt
      (w.constant i r ⟨x.val,hi x.property⟩ hr)

theorem diff_local (t : Fin 2 → ι) : IsLocallyConstant (w.diff hv t) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  obtain ⟨r,hr⟩ := covers hv x.val
  have hm : ∀ᶠ y : meet U t in 𝓝 x, y.val ∈ V r :=
    continuous_subtypeVal.continuousAt ((V r).isOpen.mem_nhds hr)
  filter_upwards [hm, w.local_coord (W := meet U t) (t 1) r (fun _ hx ↦ hx 1) x hr,
    w.local_coord (W := meet U t) (t 0) r (fun _ hx ↦ hx 0) x hr] with y hy h₁ h₀
  rw [w.diff_eq hv t _ r hy,w.diff_eq hv t _ r hr,h₁,h₀]

def cochain : A (GX X G) U 1 := fun t ↦ ⟨w.diff hv t, w.diff_local hv t⟩

theorem closed : d (GX X G) U 1 (w.cochain hv) = 0 := by
  funext t
  obtain ⟨i,j,k,rfl⟩ : ∃ i j k, t = ![i,j,k] :=
    ⟨t 0,t 1,t 2,by funext l; fin_cases l <;> rfl⟩
  let W := meet U ![i,j,k]
  have f : W ≤ U i := fun _ hx ↦ hx 0
  have g : W ≤ U j := fun _ hx ↦ hx 1
  have l : W ≤ U k := fun _ hx ↦ hx 2
  apply Subtype.ext
  funext x
  have e := congrArg (eval G x) (OrderedCech.delta_one (GX X G).obj U (w.cochain hv) i j k f g l)
  refine e.trans ?_
  let r := (covers hv x.val).choose
  change (w.ψ k r ⟨x.val,l x.property⟩ - w.ψ j r ⟨x.val,g x.property⟩) -
    (w.ψ k r ⟨x.val,l x.property⟩ - w.ψ i r ⟨x.val,f x.property⟩) +
    (w.ψ j r ⟨x.val,g x.property⟩ - w.ψ i r ⟨x.val,f x.property⟩) = 0
  abel

end Coordinates

end DegreeOne

end ANNS.ChapterII.OrderedCech.TopologicalComparison
