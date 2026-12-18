module

public import Oka.SplitExtensionProjection

/-! Germs of nilpotent sections generate the relative summand of the split extension, in all stalks on their neighbourhood of generation. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SplitExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf SiteSections StalkRing Normalize AnalyticChart RegularSequence AnalyticGerm Stein.Thickening
variable {X : Type} [TopologicalSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {A : Functions X}
variable (T : Thickening R A) (M : SheafOfModules.{0} R)
variable {U W P Q : Opens X} {x : X} {I : Type}

def direction (s : Sec M U) (x : X) : stalk (sheaf T M) x :=
  if h : x ∈ U then germ (sheaf T M) h (nil T M U s) else 0

theorem direction_at (s : Sec M U) (h : x ∈ U) :
    direction T M s x = germ (sheaf T M) h (nil T M U s) :=
  dite_eq_left h

theorem local_direction (s : Sec M U) (h : x ∈ U) :
    SectionAt (sheaf T M) x (direction T M s) :=
  ⟨U,h,nil T M U s,fun _ hy => (direction_at T M s hy).symm⟩

theorem directions_zero (s t : Sec M U) (x : X) :
    direction T M s x * direction T M t x = 0 := by
  by_cases h : x ∈ U
  · rw [direction_at T M s h,direction_at T M t h,← map_mul]
    exact (congrArg (germ (sheaf T M) h)
      (Pair.square (nil T M U s) (nil T M U t) rfl rfl)).trans (map_zero _)
  simp [direction,h]

variable (m : M.IsFiniteType)

theorem direction_scale (s : Sec M U) (c : Coeff R W) (i : W ≤ U) (h : x ∈ W) :
    into T M m x (germ R h c) * direction T M s x =
      germ (sheaf T M) h (nil T M W (c • rst M i s)) := by
  rw [into_germ,direction_at T M s (i h),← StalkRing.restrict (sheaf T M) i h,← map_mul]
  change germ (sheaf T M) h (incl T M W c * cut T M i (nil T M U s)) = _
  rw [cut_nil,scale]

theorem generate_at [Fintype I] (s : I → Sec M U) (h : Generates M s) (hx : x ∈ U)
    (t : stalk (sheaf T M) x) :
    ∃ (a : stalk R x) (c : I → stalk R x),
      into T M m x a + ∑ i, into T M m x (c i) * direction T M (s i) x = t := by
  obtain ⟨W,i,hw,b,rfl⟩ := StalkRing.repr t hx
  let z : Pair T M W := b
  obtain ⟨D,k,hd,c,e⟩ := h.expand i z.snd x hw
  refine ⟨germ R hd (ρ R k z.fst),fun l => germ R hd (c l),?_⟩
  rw [into_germ,← StalkRing.restrict (sheaf T M) k hd b]
  simp only [direction_scale T M m _ _ (k.trans i) hd]
  rw [← map_sum,← map_add]
  apply congrArg (germ (sheaf T M) hd)
  change incl T M D _ + (∑ l, nil T M D (c l • rst M (k.trans i) (s l))) = cut T M k z
  rw [← map_sum,e]
  exact parts T M (cut T M k z)
end Oka.Grauert.SplitExtension
