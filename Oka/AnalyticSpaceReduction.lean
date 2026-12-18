module

public import Oka.AnalyticSpaceImmersionIdeal
public import Oka.AnalyticSpaceReduced
public import Oka.NormalizeNormalDomain

/-! Reduction is a closed immersion, with kernel equal to the nilradical of each local ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}

theorem reduction_stalk (X : AnalyticSpace) (x : X) :
    (redMap X).stalkMap x = reduce X.T x := by
  apply RingHom.ext
  intro s
  obtain ⟨U,_,h,a,rfl⟩ := StalkRing.repr s (show x ∈ (⊤ : Opens X) from trivial)
  exact (pullAt_germ (redMap X).lift x (show (redMap X).base x ∈ U from h) a).trans
    (reduce_germ X.T h a).symm

theorem reduction_closed (X : AnalyticSpace) : ClosedImmersion (redMap X) where
  closed := (Homeomorph.refl X).isClosedEmbedding
  onto x := (reduction_stalk X x).symm ▸ reduce_onto X.T x

theorem reduction_nil (X : AnalyticSpace) (x : X) :
    ∃ n : ℕ, RingHom.ker (reduce X.T x) ^ n ≤ (⊥ : Ideal (X.LocalRing x)) := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (kernel_fg X.T x)
  intro s hs
  obtain ⟨n,h⟩ := kernel_nil X.T x s hs
  exact Ideal.mem_radical_iff.mpr ⟨n,h⟩

theorem reduction_kernel (X : AnalyticSpace) (x : X) :
    RingHom.ker (reduce X.T x) = nilradical (X.LocalRing x) := by
  ext s
  rw [mem_nilradical]
  refine ⟨kernel_nil X.T x s,fun h => ?_⟩
  let _ : IsReduced (Normalize.baseStalk X.A x) := Normalize.reduced_stalk X.A x
  exact IsNilpotent.eq_zero (h.map (reduce X.T x))

theorem reduction_natural (f : X ⟶ Y) (x : X) (s : Y.LocalRing (f.base x)) :
    reduce X.T x (f.stalkMap x s) = (reduceMap f).stalkMap x (reduce Y.T (f.base x) s) := by
  have a : (reduceMap f ≫ redMap Y).base x = f.base x := rfl
  have b : (redMap X ≫ f).base x = f.base x := rfl
  refine (DFunLike.congr_fun (reduction_stalk X x).symm _).trans ?_
  exact (comp_stalk (redMap X) f x s).symm.trans
    ((DFunLike.congr_fun (at_equal (red_naturality f).symm x b a) s).trans
      ((comp_stalk (reduceMap f) (redMap Y) x s).trans
        (congrArg ((reduceMap f).stalkMap x) (DFunLike.congr_fun (reduction_stalk Y _) s))))

variable {U : Type} [TopologicalSpace U] [T2Space U] [LocallyCompactSpace U]
  [SecondCountableTopology U] {A : Functions U}

theorem reduce_identity (a : Atlas A) (x : U) (s : (ofReduced a).LocalRing x) :
    reduce (ofReduced a).T x s = s := by
  obtain ⟨V,_,h,t,rfl⟩ := StalkRing.repr s (show x ∈ (⊤ : Opens U) from trivial)
  exact reduce_germ (ofReduced a).T h t
end Oka.Grauert.AnalyticSpace
