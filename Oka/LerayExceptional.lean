module

public import Oka.LerayPairObstruction
public import Oka.LerayDimension

/-! A single coherent sheaf detects infinitely many exceptional fibres over a Stein space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Leray
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre Remmert SupportedFibres
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {Z E K : Set X} {L : Set Y} {I : Type}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M : SheafOfModules.{0} R}

def exceptional (f : TopCat.of X ⟶ TopCat.of Y) (Z : Set X) :=
  {p | (Z ∩ Fiber f p).Infinite}

def FiniteOn (c : ℂ →+* Coeff R ⊤) (Z : Set X) (q : ℕ) : Prop :=
  ∀ N : SheafOfModules.{0} R, moduleSupport N ⊆ Z → Coherent R N → FiniteH c N q

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (g : Map A B f) (H : IsStein B)
variable (hz : AnalyticSubset A Z) (hf : IsProperMap (fun x : Z => f x.val))

include a b g H hz hf in
theorem infinite_first (hi : (exceptional f Z).Infinite) :
    ∃ N : SheafOfModules.{0} A.R, moduleSupport N ⊆ Z ∧ Coherent A.R N ∧
      ¬FiniteH a.scalars N 1 := by
  obtain ⟨E,i,he,d,I,inf,⟨r⟩⟩ := choose_pairs a b g H hz hf hi
  have hE := a.analytic_discrete he (Convexity.isolated d)
  let w := SupportedFibres.restrict A i
  refine ⟨kernel w,?_,kernel_coherent w (quotient_coherent a hz)
    (quotient_coherent a hE),relative_infinite a i (isolated_of he d) r⟩
  have e := Principal.support_kernel w
  rwa [quotient_support,hz.closed.closure_eq] at e

include a b g H in
theorem infinite_ideal (h : IsProperMap f) (hi : {p | (Fiber f p).Infinite}.Infinite) :
    ∃ E : Set X, IsClosed E ∧ _root_.IsDiscrete E ∧
      ¬FiniteH a.scalars (A.vanishingIdeal E) 1 := by
  have hp : IsProperMap (fun x : (univ : Set X) => f x.val) :=
    h.comp isClosed_univ.isClosedEmbedding_subtypeVal.isProperMap
  obtain ⟨E,_,he,d,I,inf,⟨r⟩⟩ := choose_pairs a b g H (analytic_univ A) hp
    (by simpa only [univ_inter] using hi)
  exact ⟨E,he,d,absolute_infinite a (isolated_of he d) r⟩

variable {T : Thickening R A} {D : Thickening S B}
variable (u : Layers.Lift T D g) (c : ℂ →+* Coeff S ⊤) (hc : (D.map ⊤).comp c = b.scalars)
include hc

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem pull_constants (a : Atlas A) :
    (T.map ⊤).comp ((pull u.σ ⊤).comp c) = a.scalars := by
  ext z
  exact (u.square ⊤ (c z)).trans ((congrArg (pull g.ringMap ⊤) (DFunLike.congr_fun hc z)).trans
    (DFunLike.congr_fun (g.scalars a b) z))

include a b H u

theorem finite_positive (h : ProperSupport f M) (d : (exceptional f (moduleSupport M)).Finite)
    (q : ℕ) (hq : 0 < q) : FiniteOn ((pull u.σ ⊤).comp c) (moduleSupport M) q := by
  intro N hZ hN
  apply (finite_iff q u a b H (h.mono hZ) hN c hc).mpr
  exact d.subset fun p hp hfin =>
    SupportedFibres.vanishing u M p a b h hfin q hq N hZ hN hp

theorem finite_first (h : ProperSupport f M) (hM : Coherent R M)
    (e : FiniteOn ((pull u.σ ⊤).comp c) (moduleSupport M) 1) :
    (exceptional f (moduleSupport M)).Finite := by
  by_contra hi
  obtain ⟨N,i,hn,hv⟩ := infinite_first a b g H (support_analytic_thickening T a hM) h hi
  exact hv ((finiteH_forget T a _ (pull_constants b g u c hc a) N 1).mp
    (e _ i (Layers.restriction T hn)))
end Oka.Grauert.Leray
