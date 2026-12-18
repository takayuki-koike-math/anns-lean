module

public import Oka.ClosedQuotientFactorCriterion
public import Oka.ClosedQuotientKernel
public import Oka.SteinFactorEmbedding
public import Oka.ThickMap

/-! The induced holomorphic map to any reduced subset containing the image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Restriction
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (F : ∀ y : Y, Ideal (stalk S y))
variable {U V W : Opens Y} {y : Y} {E : Set Y}
variable {P Q L : Opens E} {p : E} {I J : Type}
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {x : X}
variable (e : ∀ x : X, f x ∈ E)
variable {A : Functions X} {g : Grauert.Map A B f} {T : Thickening R A}
variable (u : Layers.Lift T D g)

def intoMap (g : Grauert.Map A B f) :
    Grauert.Map A (B.induced E) (into f e) := by
  apply Grauert.Map.ofPull
  intro P t
  apply SteinFactor.local_glue
  intro x
  obtain ⟨Q,i,hq,V,j,s,r⟩ := Induced.rep (A := B) (Y := P) t (into f e x) x.property
  let W := Transfer.pre (into f e) Q
  let m : W ≤ Transfer.pre f V := fun z hz => j ⟨into f e z,hz⟩
  refine ⟨W,pre_le _ i,hq,ρ A.R m (pull g.ringMap _ s),fun y => ?_⟩
  exact (A.res m y _).trans ((g.ev s ⟨y.val,m y.property⟩).trans
    (r ⟨into f e y,y.property⟩))

theorem square_of_factor (l : ∀ p : E, F p.val ≤ maximal D p.val)
    {τ : sheaf D F E ⟶ ((Opens.map (into f e)).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology E) (Opens.grothendieckTopology X)).obj R} (t : Factors D F e u.σ τ) (s : Coeff (sheaf D F E) P) :
    T.map (Transfer.pre (into f e) P) (pull τ P s) =
      pull (intoMap e g).ringMap P (ringPart (reduction D F l) P s) := by
  apply A.ext
  intro z
  let p := into f e z.val
  obtain ⟨U,hu,_,j,v,d⟩ := local_project D F s (show p ∈ P from z.property)
    (show p.val ∈ (⊤ : Opens Y) from trivial)
  let i := pre_le (into f e) j
  let y : Transfer.pre (into f e) (Restriction.cut E U) := ⟨z.val,hu⟩
  refine (A.res i y _).symm.trans ?_
  rw [← T.map_res i,pull_res τ j,d,t U]
  change A.ev (⟨z.val,hu⟩ : Transfer.pre f U) (T.map _ (pull u.σ U v)) = _
  rw [u.square,g.ev,(intoMap e g).ev]
  have d' := congrArg ((B.induced E).ev (⟨p,hu⟩ : Restriction.cut E U))
    (congrArg (ringPart (reduction D F l) (Restriction.cut E U)) d)
  rw [reduction_res,(B.induced E).res,reduction_project,scalar_eval] at d'
  exact d'.symm
end Oka.Grauert.ClosedQuotient
