module

public import Oka.AnalyticDimensionParameterOpen

/-! A local fibre dimension inequality for holomorphic maps of arbitrary analytic subsets. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm AnalyticSets
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable {d n : ℕ}
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable {D : Set Y} {V : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}

theorem map_bound (a : Atlas A) (b : Atlas B) (g : Map A B f)
    (h : AnalyticSubset A E) (e : AnalyticSubset B D) (hp : p ∈ E) (i : MapsTo f E D)
    (u : localDim B D (f p) ≤ d) (v : localDim A (E ∩ Fiber f (f p)) p ≤ n) :
    localDim A E p ≤ ((d+n : ℕ) : _) := by
  obtain ⟨V,_,hv,H⟩ := b (f p) ⊤ trivial
  obtain ⟨U,r,hu,G⟩ := a p (pre f V) hv
  let _ : LocallyCompactSpace V := V.isOpen.locallyCompactSpace
  let _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let z : U := ⟨p,hu⟩
  let l (x : U) : V := ⟨f x.val,r x.property⟩
  have cl : Continuous l := (f.hom.continuous.comp continuous_subtypeVal).subtype_mk _
  have he := AnalyticSets.inter h (analytic_fibre g b (f p))
  obtain ⟨s,t⟩ := parameters (open_atlas b V) H (open_analytic b e V)
    ((open_localDim b e (l z)).le.trans u)
  obtain ⟨w,c⟩ := parameters (open_atlas a U) G (open_analytic a he U)
    ((open_localDim a he z).le.trans v)
  choose q eq using fun j => g.pull_global r (s j)
  have m : Parameters (onOpen A U) (Subtype.val ⁻¹' E) z (Fin.append q w) := by
    unfold Parameters at t c
    have y := (cl.tendsto z).eventually t
    filter_upwards [c,y] with x hx hy k ep
    have ll : l x = l z := by
      apply hy (i k)
      funext j
      have a' := congrFun ep (Fin.castAdd n j)
      simp only [Functions.tuple,Fin.append_left,eq] at a'
      exact a'
    refine hx ⟨k,congrArg Subtype.val ll⟩ ?_
    funext j
    simpa only [Functions.tuple,Fin.append_right] using congrFun ep (Fin.natAdd d j)
  exact (open_localDim a h z).symm.le.trans (m.bound (open_atlas a U) (open_analytic a h U) hp)

theorem dimension_le (a : Atlas A) (b : Atlas B) (g : Map A B f)
    (h : AnalyticSubset A E) (e : AnalyticSubset B D) (hp : p ∈ E) (i : MapsTo f E D) :
    localDim A E p ≤ localDim B D (f p) + localDim A (E ∩ Fiber f (f p)) p := by
  obtain ⟨d,u⟩ := localDim_finite b (i hp)
  obtain ⟨n,v⟩ := localDim_finite a (show p ∈ E ∩ Fiber f (f p) from ⟨hp,rfl⟩)
  simpa only [Nat.cast_add,← u,← v] using map_bound a b g h e hp i u.le v.le
end Oka.Grauert.AnalyticDimension
