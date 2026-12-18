module

public import Oka.ProductGermSlices

/-! Swapping the factors on the actual product stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProductGerm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm Cartesian
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable (a : Atlas A) (b : Atlas B) {x : X} {y : Y}
variable {I J : Type} {f : X → ℂ} {g : Y → ℂ} {H : X × Y → ℂ}

abbrev swap (x : X) (y : Y) : P a b x y →+* P b a y x :=
  onStalk (pairMap a b (Cartesian.atlas b a) (sndMap b a) (fstMap b a)) (y,x)

theorem rep_swap {s : P a b x y} (h : Rep (product a b) s H) :
    Rep (product b a) (swap a b x y s) (fun z => H (z.2,z.1)) :=
  Rep.pull (pairMap a b (Cartesian.atlas b a) (sndMap b a) (fstMap b a)) (x := (y,x)) h

theorem swap_fst (x : X) (y : Y) (s : baseStalk A x) :
    swap a b x y (fst a b x y s) = snd b a y x s := by
  obtain ⟨f,h⟩ := represents s
  exact (rep_swap a b (rep_fst a b y h)).unique (rep_snd b a y h)

theorem swap_snd (x : X) (y : Y) (s : baseStalk B y) :
    swap a b x y (snd a b x y s) = fst b a y x s := by
  obtain ⟨g,h⟩ := represents s
  exact (rep_swap a b (rep_snd a b x h)).unique (rep_fst b a x h)

theorem swap_swap (s : P a b x y) : swap b a y x (swap a b x y s) = s := by
  obtain ⟨f,h⟩ := represents s
  exact (rep_swap b a (rep_swap a b h)).unique h

def swapEquiv (x : X) (y : Y) : P a b x y ≃+* P b a y x where
  toFun := swap a b x y
  invFun := swap b a y x
  left_inv := swap_swap a b
  right_inv := swap_swap b a
  map_mul' := map_mul _
  map_add' := map_add _
end Oka.Grauert.ProductGerm
