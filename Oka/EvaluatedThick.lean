module

public import Oka.EvaluatedExpansion
public import Oka.ThickMap
public import Oka.SteinFactorEmbedding

/-! Evaluation of a thickening and recovery of its holomorphic map from an evaluation-preserving ring map. -/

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
variable {f : TopCat.of X ⟶ TopCat.of Y} {x y : X}
variable {U W : Opens X} {V D : Opens Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {A : Functions X} {B : Functions Y}
variable {T : Thickening R A} {E : Thickening S B}
variable {σ : S ⟶ direct R f} {g : Grauert.Map A B f}

def ofThick (T : Thickening R A) : Evaluated R where
  ev x := (A.ev x).comp (T.map _)
  res := by
    intro U W i x s
    change A.ev x (T.map W (ρ R i s)) = _
    rw [T.map_res,A.res]
    rfl
  continuous s := A.cont (T.map _ s)

theorem values (u : Layers.Lift T E g) : Values (ofThick T) (ofThick E) u.σ := by
  intro V s x
  change A.ev x (T.map _ (pull u.σ V s)) = _
  rw [u.square]
  exact g.ev (E.map V s) x

namespace Values
variable (h : Values (ofThick T) (ofThick E) σ)

def hol : Grauert.Map A B f := by
  apply Grauert.Map.ofPull
  intro V s
  apply SteinFactor.local_glue
  intro x
  obtain ⟨W,i,hx,t,w⟩ := E.onto s (f x.val) x.property
  change E.map W t = ρ B.R i s at w
  refine ⟨pre f W,pre_le f i,hx,T.map _ (pull σ W t),fun y => (h W t y).trans ?_⟩
  change B.ev _ (E.map W t) = _
  rw [w,B.res]

def lift : Layers.Lift T E h.hol where
  σ := σ
  square V s := A.ext fun x => (h V s x).trans (h.hol.ev (E.map V s) x).symm

end Values
end Oka.Grauert.Evaluated
