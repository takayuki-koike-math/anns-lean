module

public import Oka.CutSections

/-! The geometric cut on an intersection is given by the pulled-back parameter. Shrinking both directions makes the inclusion relatively compact. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Cech
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : Map A B f} {sm : Montel.Smooth B}
variable {M : SheafOfModules.{0} A.R}
variable {U L : Opens X} {p : Y} {V W O : Opens Y}
variable {I : Type} {l : List I} {Ω Λ : I → Opens X} {n : ℕ}


theorem area_stein [T2Space X] [T2Space Y] (g : Map A B f) (hs : ∀ i, SteinOpen A (Ω i))
    (hv : SteinOpen B V) (t : Pick l (n+1)) :
    SteinOpen A (area Ω (pre f V) t) := by
  rw [area_eq]
  exact (finite_stein Ω hs _ (indices_nonempty t)).graph g hv

def part (g : Map A B f) (Ω : I → Opens X) (s : Coeff B.R V) (t : Pick l n) :=
  ρ A.R (area_le (Ω := Ω) t) (pull g.ringMap V s)

theorem part_res (g : Map A B f) (Ω : I → Opens X) (s : Coeff B.R V)
    (k : W ≤ V) (t : Pick l n) :
    ρ A.R (Cech.mono (le_refl Ω) (pre_le f k) t) (part g Ω s t) =
      part g Ω (ρ B.R k s) t := by
  unfold part
  rw [← pull_res,Transfer.rr,Transfer.rr]

theorem area_cut (g : Map A B f) (Ω : I → Opens X) (V : Opens Y)
    (s : B.Global) (t : Pick l n) :
    OpenCut A (part g Ω (coord V s) t)
      (Cech.mono (le_refl Ω) (pre_le f (edgeLe V s)) t) := by
  intro x
  unfold part coord
  rw [A.res,g.ev,B.res]
  obtain ⟨x,e⟩ := x
  dsimp only
  rw [area_eq] at e
  rw [area_eq]
  exact ⟨fun hx => hx.1.2,fun hx => ⟨⟨e.1,hx⟩,e.2⟩⟩

theorem area_compact [T2Space X] [T2Space Y] (C : PairCover A f p) {l : List C.I} (k : W ≤ V)
    {K : Compacts V} (hk : Inside k K) (t : Pick l (n+1)) :
    IsCompact (closure (area C.small (pre f W) t : Set X)) ∧
      closure (area C.small (pre f W) t : Set X) ⊆ area C.large (pre f V) t := by
  rw [area_eq,area_eq]
  have e := closure_mono (show ((↑(pre f W ⊓ (indices t).inf C.small)) : Set X) ⊆
      ↑((indices t).inf C.small) from inter_subset_right)
  refine ⟨(C.intersect_compact _ (indices_nonempty t)).of_isClosed_subset isClosed_closure e,?_⟩
  have h : IsClosed (f ⁻¹' (Subtype.val '' (K : Set V))) :=
    (K.isCompact.image continuous_subtypeVal).isClosed.preimage f.hom.continuous
  have j : (↑(pre f W ⊓ (indices t).inf C.small) : Set X) ⊆
      f ⁻¹' (Subtype.val '' (K : Set V)) := fun x hx => ⟨_,hk ⟨f x,hx.1⟩,rfl⟩
  intro x hx
  obtain ⟨y,_,he⟩ := closure_minimal j h hx
  exact ⟨show f x ∈ V from he ▸ y.property,C.intersect_inside _ (e hx)⟩

def areaAxis (g : Map A B f) (M : SheafOfModules.{0} A.R) (Ω : I → Opens X)
    (s : Coeff B.R V) (k : W ≤ V) (t : Pick l n) :=
  termAxis M (part g Ω s t) (Cech.mono (le_refl Ω) (pre_le f k) t)

theorem family_axis (g : Map A B f) (M : SheafOfModules.{0} A.R) (Ω : I → Opens X)
    (l : List I) (n : ℕ) (s : Coeff B.R V) (k : W ≤ V) :
    termAxis (Cech.sheaf g.ringMap M Ω l n) s k =
      familyAxis (I := Pick l n) (areaAxis g M Ω s k) := by
  have e : (termAxis (Cech.sheaf g.ringMap M Ω l n) s k).term =
      (familyAxis (I := Pick l n) (areaAxis g M Ω s k)).term := by
    funext j
    apply AddMonoidHom.ext
    intro x
    funext t
    let z := rst M (Cech.mono (le_refl Ω) (pre_le f k) t)
      ((show Co M Ω (pre f V) l n from x) t)
    change part g Ω (ρ B.R k s ^ j) t • z =
      (ρ A.R (Cech.mono (le_refl Ω) (pre_le f k) t) (part g Ω s t) ^ j) • z
    rw [part_res g Ω s k t]
    simp only [part,map_pow]
  exact congrArg (Axis.mk (termAxis (Cech.sheaf g.ringMap M Ω l n) s k).coord) e

end Oka.Grauert.Cut
