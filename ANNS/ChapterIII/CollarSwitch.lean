module

public import ANNS.ChapterIII.CollarRegular

/-! # ANNS III.2.158. A smooth interchange of height and the auxiliary parameter -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1480000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Collar

open Set Filter Metric ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open Oka.Stein Oka.Grauert
open ANNS.ChapterIII.Bumping.Support
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Functions X} {K : Set X} {U W : Opens X} {v : X → ℝ}
    {p : X} {a b : Coordinate A}
variable {f g : X × ℝ → X × ℝ} {z : X × ℝ}
variable {S : Set (X × ℝ)} {e h : OpenPartialHomeomorph (X × ℝ) (X × ℝ)}
variable {P : X × ℝ → X}

abbrev zeroSection (K : Set X) : Set (X × ℝ) := K ×ˢ ({0} : Set ℝ)

/-- A change of coordinates in the ambient product that exchanges the
    two height functions, while fixing every point of the zero section. -/
structure Switch (A : Functions X) (v : X → ℝ) (K : Set X)
    (e : OpenPartialHomeomorph (X × ℝ) (X × ℝ)) : Prop extends
    SmoothAlong A (zeroSection K) e where
  height : ∀ y ∈ e.source, (e y).2 = v y.1 ∧ v (e y).1 = y.2

theorem Switch.symm (h : Switch A v K e) : Switch A v K e.symm := by
  refine ⟨h.toSmoothAlong.symm,?_⟩
  intro y hy
  have r := h.height _ (e.map_target hy)
  rw [e.right_inv hy] at r
  exact ⟨r.2.symm,r.1.symm⟩

theorem switch_of_motion [T2Space X] [Nonempty X] (d : Coordinates A) (l : Smooth A v)
    (k : IsCompact K) (u : ∀ x ∈ K, v x = 0) (h : Motion A P)
    (q : ∀ x ∈ K, 0 < speed v P x) :
    ∃ e, Switch A v K e := by
  have c : IsCompact (zeroSection K) := k.prod isCompact_singleton
  obtain ⟨L,b,t⟩ := invert d c (f := entry v P) (by
    rintro ⟨x,r⟩ ⟨hx,hr⟩
    change r = 0 at hr
    subst r
    exact h.entry_regular l d (u _ hx) (q _ hx))
  obtain ⟨R,g,j⟩ := invert d c (f := finish v P) (by
    rintro ⟨x,r⟩ ⟨hx,hr⟩
    change r = 0 at hr
    subst r
    exact h.finish_regular l d (u _ hx) (q _ hx))
  refine ⟨L.symm.trans R,b.symm.trans g,?_⟩
  intro z hz
  have w := L.right_inv (show z ∈ L.target from hz.1)
  rw [t] at w
  rw [OpenPartialHomeomorph.trans_apply,j]
  have x := congrArg Prod.fst w
  have y := congrArg Prod.snd w
  exact ⟨congrArg v x,y⟩

theorem switch [T2Space X] [Nonempty X] (d : Coordinates A) (l : Smooth A v)
    (k : IsCompact K) (u : ∀ x ∈ K, v x = 0) (r : ∀ x ∈ K, Regular A v x) :
    ∃ e, Switch A v K e := by
  obtain ⟨P,m,_,q⟩ := transversal d l k r
  exact switch_of_motion d l k u m q

end ANNS.ChapterIII.Bumping.Collar

