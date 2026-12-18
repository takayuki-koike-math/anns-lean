module

public import Oka.EvaluatedFunctions
public import Oka.SteinFactorEmbedding
public import Oka.RingedChartReduction

/-! A chart of ringed spaces preserving evaluations gives an analytic chart on the reductions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Evaluated
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {A : Functions X} {T : Thickening R A}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Ringed.Arrow R S f}
variable {e : Evaluated S} {U : Opens X} {P : Opens Y}

/-- The equality is required only for sections of the full sheaf, before sheafifying the reduction. -/
structure Compatible (T : Thickening R A) (e : Evaluated S) (σ : Ringed.Arrow R S f) :
    Prop extends Ringed.OpenChart σ where
  values : ∀ (P : Opens Y) (s : Coeff S P) (x : pre f P),
    A.ev x (T.map _ (pull σ P s)) = e.ev ⟨f x,x.property⟩ s

namespace Compatible
variable (k : Compatible T e σ)

def map : Grauert.Map A e.functions f := by
  apply Grauert.Map.ofPull
  intro P s
  apply SteinFactor.local_glue
  intro x
  obtain ⟨Q,i,h,t,d⟩ := e.red_onto s (f x.val) x.property
  refine ⟨pre f Q,pre_le f i,h,_,fun y => (k.values Q t y).trans ?_⟩
  rw [← e.red_ev,d,e.functions.res]

theorem reduction : Ringed.ReductionChart σ T k.map e.π where
  toOpenChart := k.toOpenChart
  square P s := A.ext fun x => (k.values P s x).trans (k.map.ev (e.red P s) x).symm

include k

theorem forward (r : (P : Set Y) ⊆ range f) (a : Coeff A.R (pre f P)) :
    ∃ b : Coeff e.functions.R P, ∀ x : pre f P,
      A.ev x a = e.functions.ev ⟨f x,x.property⟩ b := by
  choose g hg using fun y : P => r y.property
  let w (y : P) := A.ev ⟨g y,show f (g y) ∈ P from (hg y).symm ▸ y.property⟩ a
  have d (x : pre f P) : A.ev x a = w ⟨f x,x.property⟩ :=
    congrArg (fun z => A.ev z a) (Subtype.ext (k.embedding.injective (hg ⟨f x,x.property⟩).symm))
  suffices H : ∃ b : Coeff e.functions.R P, ∀ y : P, e.functions.ev y b = w y by
    obtain ⟨b,h⟩ := H
    exact ⟨b,fun x => (d x).trans (h _).symm⟩
  apply SteinFactor.local_glue
  rintro ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := r hy
  obtain ⟨U,i,h,s,t⟩ := T.onto a x hy
  obtain ⟨Q,l,q,rfl⟩ := k.smaller i
  obtain ⟨b,rfl⟩ := (k.sections Q q).surjective s
  refine ⟨Q,l,h,e.red Q b,?_⟩
  rintro ⟨z,hz⟩
  obtain ⟨u,rfl⟩ := q hz
  let v : pre f Q := ⟨u,hz⟩
  change T.map _ _ = _ at t
  exact (k.values Q b v).symm.trans ((congrArg (A.ev v) t).trans
    ((A.res i v a).trans (d ⟨u,i hz⟩)))

theorem chart : Chart A e.functions f where
  emb := k.embedding
  pull := by
    intro U P m b
    have i : U ≤ pre f P := fun _ h => m h
    exact ⟨ρ A.R i (pull k.map.ringMap P b),fun x _ =>
      (A.res i x _).trans (k.map.ev b _)⟩
  forward U a := by
    obtain ⟨P,h,rfl⟩ := k.image U
    obtain ⟨b,hb⟩ := k.forward h a
    refine ⟨P,b,?_,fun x _ => hb x⟩
    ext y
    exact ⟨fun hy => by obtain ⟨x,rfl⟩ := h hy; exact ⟨x,hy,rfl⟩,
      by rintro ⟨x,hx,rfl⟩; exact hx⟩
end Compatible
end Oka.Grauert.Evaluated
