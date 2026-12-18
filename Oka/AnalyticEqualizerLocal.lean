module

public import Oka.AnalyticEqualizerCoordinates
public import Oka.IdealFamilyLocal

/-! Coherent local equations for the scheme-theoretic equalizer of maps of reduced analytic spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticEqualizer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize Cartan AnalyticGerm
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {x : X} {y : Y} {I : Type}
variable {j k : TopCat.of X ⟶ TopCat.of Y} (g : Map A B j) (h : Map A B k)

theorem local_equations [T2Space Y] (a : Atlas A) (b : Atlas B) :
    IdealFamily.Local (equations g h) := by
  intro x
  by_cases t : j x = k x
  · obtain ⟨d,Z,u,v,m⟩ := exists_model b (j x)
    have n : Normalize.Model B Z u v (k x) := by rw [← t]; exact m
    have c : ∀ᶠ z in 𝓝 x, Param B Z u v (j z) ∧ Param B Z u v (k z) :=
      ((j.hom.continuous.continuousAt (x := x)).eventually m).and
        ((k.hom.continuous.continuousAt (x := x)).eventually n)
    obtain ⟨L,q,o,w⟩ := mem_nhds_iff.mp c
    let U : Opens X := ⟨L,o⟩
    let δ (i : Fin d) (z : X) := u (j z) i - u (k z) i
    have l (i : Fin d) (z : X) (hz : z ∈ U) : Hol A z (δ i) :=
      (pull_hol g ((q hz).1.coordinates (ContinuousLinearMap.proj i))).sub
        (pull_hol h ((q hz).2.coordinates (ContinuousLinearMap.proj i)))
    choose s hs using fun i => Normalize.glue (l i)
    refine ⟨U,w,Fin d,inferInstance,s,fun z hz => ?_⟩
    exact coordinates g h a (q hz).1 (q hz).2
      (r := fun i => germ A.R hz (s i)) (fun i => ⟨U,hz,s i,rfl,hs i⟩)
  · let U : Opens X := ⟨{z | j z = k z}ᶜ,
      (isClosed_eq j.hom.continuous k.hom.continuous).isOpen_compl⟩
    refine ⟨U,t,Unit,inferInstance,fun _ => 1,fun z hz => ?_⟩
    rw [away g h hz]
    symm
    refine Ideal.eq_top_of_isUnit_mem _ ?_ isUnit_one
    exact Ideal.subset_span ⟨(),map_one (germ A.R hz)⟩
end Oka.Grauert.AnalyticEqualizer
