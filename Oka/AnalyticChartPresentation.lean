module

public import Oka.AnalyticChartGluing
public import Oka.AnalyticGermMaps

/-! Local analytic presentations of thickenings by reduced function germs, specifying the action of the ground field. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize RegularSequence AnalyticGerm AnalyticEvaluation
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {D : Functions Z}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {L : TopCat.Sheaf RingCat.{0} (TopCat.of Z)}
variable {x : X} {y : Y} {z : Z}
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : Grauert.Map A B f}
variable {T : Thickening R A} {E : Thickening S B}
variable {P : Opens X} {U : Opens Y}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {b : Atlas B} {i : X → Y} {μ : ∀ x : X, baseStalk B (i x) →+* stalk R x}

/-- The lift preserves the indicated complex structures, including on nilpotents. -/
def Preserves (u : Layers.Lift T E g) (d : ℂ →+* Coeff R ⊤) (c : ℂ →+* Coeff S ⊤) : Prop :=
  ∀ (x : X) (w : ℂ), pullAt u x (global S (f x) (c w)) = global R x (d w)

theorem preserves_iff (u : Layers.Lift T E g) :
    Preserves u d c ↔ ∀ w, Transfer.pull u.σ ⊤ (c w) = d w := by
  constructor
  · intro h w
    exact GermFamily.germ_ext fun x =>
      (pullAt_global u x (c w)).symm.trans (h x.val w)
  intro h x w
  rw [pullAt_global,h]

theorem reduced (a : Atlas A) (b : Atlas B) (g : Grauert.Map A B f) :
    Preserves (liftReduced g) a.scalars b.scalars :=
  fun x w => onStalk_scalar g a b x w

theorem Preserves.comp {k : TopCat.of Y ⟶ TopCat.of Z} {l : Grauert.Map B D k}
    {G : Thickening L D} {u : Layers.Lift T E g} {v : Layers.Lift E G l}
    {e : ℂ →+* Coeff L ⊤} (h : Preserves u d c) (j : Preserves v c e) :
    Preserves (u.comp v) d e := by
  intro x w
  exact (u.comp_stalk v x _).trans ((congrArg (pullAt u x) (j (f x) w)).trans (h x w))

/-- A local quotient presentation centred at x. The ambient map and stalk maps
are total functions. Their behaviour off a neighbourhood of x is immaterial.
Surjectivity is required only at x. -/
structure Presentation (T : Thickening R A) (d : ℂ →+* Coeff R ⊤)
    (b : Atlas B) (i : X → Y) (μ : ∀ t : X, baseStalk B (i t) →+* stalk R t)
    (x : X) : Prop where
  cont : ContinuousAt i x
  onto : Function.Surjective (μ x)
  residue : ∀ᶠ t in 𝓝 x, ∀ r, StalkRing.eval T t (μ t r) = StalkRing.eval (unthick B) (i t) r
  constants : ∀ᶠ t in 𝓝 x, ∀ w, μ t (scalar b (i t) w) = global R t (d w)
  sections : ∀ w : Y → ℂ, Hol B (i x) w → SectionAt R x (fun t => μ t (value B (i t) w))

def PresentedAt (T : Thickening R A) (d : ℂ →+* Coeff R ⊤) (x : X) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (B : Functions Y) (b : Atlas B)
    (i : X → Y) (μ : ∀ t : X, baseStalk B (i t) →+* stalk R t), Presentation T d b i μ x

def Presented (T : Thickening R A) (d : ℂ →+* Coeff R ⊤) : Prop :=
  ∀ x, PresentedAt T d x

theorem of_lift (b : Atlas B) (u : Layers.Lift T (unthick B) g)
    (h : Preserves u d b.scalars) (k : Function.Surjective (pullAt u x)) :
    Presentation T d b f (pullAt u) x where
  cont := f.hom.continuous.continuousAt
  onto := k
  residue := Eventually.of_forall (eval_pullAt u)
  constants := Eventually.of_forall h
  sections := local_pull u x

theorem presented (a : Atlas A) : Presented (unthick A) a.scalars := by
  intro x
  let g := Grauert.Map.id A
  refine ⟨X,_,A,a,_,_,of_lift a (liftReduced g) (reduced a a g) ?_⟩
  exact fun r => ⟨r,onStalk_id r⟩
end Oka.Grauert.AnalyticChart
