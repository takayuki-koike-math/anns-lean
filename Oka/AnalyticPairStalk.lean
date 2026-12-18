module

public import Oka.AnalyticChartLift
public import Oka.AnalyticStalkNoetherian

/-! Maps to two factors give a unique local homomorphism from the analytic product to a presented test stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticPair
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize RegularSequence AnalyticGerm AnalyticEvaluation ProductGerm Cartesian
variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
variable {A : Functions X} {B : Functions Y} {D : Functions Z} {H : Functions W}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {T : Thickening R A}
variable {d : ℂ →+* Coeff R ⊤}
variable {x : X} {y : Y} {z : Z}
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : TopCat.of X ⟶ TopCat.of Z}
variable {l : Grauert.Map A B f} {r : Grauert.Map A D g}
variable (b : Atlas B) (c : Atlas D)
variable (m : Layers.Lift T (unthick B) l) (n : Layers.Lift T (unthick D) r)

/-- Agreement with both projections from the analytic product. -/
def Extends (x : X) (θ : P b c (f x) (g x) →+* stalk R x) : Prop :=
  (∀ p, θ (fst b c (f x) (g x) p) = pullAt m x p) ∧
    ∀ q, θ (snd b c (f x) (g x) q) = pullAt n x q

theorem maximal_proper (T : Thickening R A) (x : X) : maximal T x ≠ ⊤ := by
  intro h
  have s : (1 : stalk R x) ∈ maximal T x := by rw [h]; trivial
  rw [mem_maximal,map_one] at s
  exact one_ne_zero s

theorem unique (a : Atlas A) {θ φ : P b c (f x) (g x) →+* stalk R x}
    (h : Extends b c m n x θ) (k : Extends b c m n x φ) : θ = φ := by
  let _ := StalkRing.ring T x
  let _ := StalkRing.isLocal T a x
  let _ := StalkRing.noetherian T a x
  refine ext_local b c θ φ (fun p => (h.1 p).trans (k.1 p).symm)
    (fun q => (h.2 q).trans (k.2 q).symm) (maximal T x) (maximal_proper T x) ?_
  refine Ideal.map_le_iff_le_comap.mpr fun q hq => ?_
  change θ (snd b c (f x) (g x) q) ∈ maximal T x
  rw [h.2,mem_maximal,eval_pullAt]
  exact (mem_maximal _ _).mp hq

theorem residue {θ : P b c (f x) (g x) →+* stalk R x}
    (h : Extends b c m n x θ) (p) :
    StalkRing.eval T x (θ p) = StalkRing.eval (unthick (product b c)) (f x,g x) p := by
  let α := (StalkRing.eval T x).comp θ
  let β := StalkRing.eval (unthick (product b c)) (f x,g x)
  have e : α = β := by
    refine ext_local b c α β (fun s => ?_) (fun s => ?_) ⊥ bot_ne_top ?_
    · exact (congrArg (StalkRing.eval T x) (h.1 s)).trans ((eval_pullAt m x s).trans
        (eval_pullAt (liftReduced (fstMap b c)) (f x,g x) s).symm)
    · exact (congrArg (StalkRing.eval T x) (h.2 s)).trans ((eval_pullAt n x s).trans
        (eval_pullAt (liftReduced (sndMap b c)) (f x,g x) s).symm)
    refine Ideal.map_le_iff_le_comap.mpr fun s hs => ?_
    exact (congrArg (StalkRing.eval T x) (h.2 s)).trans
      ((eval_pullAt n x s).trans ((mem_maximal _ _).mp hs))
  exact DFunLike.congr_fun e p

theorem extension (a : Atlas A) (h : AnalyticChart.PresentedAt T d x)
    (e : AnalyticChart.Preserves m d b.scalars) (k : AnalyticChart.Preserves n d c.scalars) :
    ∃! θ, Extends b c m n x θ := by
  let _ := StalkRing.ring T x
  let _ := StalkRing.isLocal T a x
  let _ := StalkRing.noetherian T a x
  obtain ⟨W,_,H,j,i,μ,v⟩ := h
  exact AnalyticEvaluation.extension b c (α := pullAt m x) (β := pullAt n x)
    (γ := μ x) (ρ := StalkRing.eval T x) j
    (fun w => (e x w).trans (v.constants.self_of_nhds w).symm)
    (fun w => (k x w).trans (v.constants.self_of_nhds w).symm)
    (eval_pullAt m x) (eval_pullAt n x) v.residue.self_of_nhds v.onto
end Oka.Grauert.AnalyticPair
