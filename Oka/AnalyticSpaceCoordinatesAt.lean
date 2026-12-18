module

public import Oka.AnalyticSpaceCoordinatesLift

/-! An analytic substitution at a point and its independence of the ambient lift. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Normalize AnalyticGerm AnalyticEvaluation SteinFactor Cartan


namespace Coordinates
variable {X Y Z W : AnalyticSpace}
variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
variable {A : Functions U} {B : Functions V}
variable {I : Type} [Fintype I]
variable (s : I → Coeff X.R ⊤) {x : X}
variable {a : Atlas A} {j : X → U} {μ : ∀ y : X, baseStalk A (j y) →+* X.LocalRing y}
variable {u : U → I → ℂ}

theorem at_of_chart {p : U} (a : Atlas A) (q : baseStalk A p →+* X.LocalRing x)
    (e : ∀ z, q (scalar a p z) = X.scalarAt x z)
    (l : ∀ r, X.residue x (q r) = StalkRing.eval (unthick A) p r)
    (h : VectorHol A p u)
    (k : ∀ i, q (value A p (fun t => u t i)) = global X.R x (s i)) :
    ∃ θ : baseStalk (O I) (base s x) →+* X.LocalRing x, At s x θ ∧
      ∀ r f, Rep (O I) r f → Hol A p (fun t => f (point (u t))) ∧
        θ r = q (value A p (fun t => f (point (u t)))) := by
  have t : u p = (base s x).val := by
    funext i
    have a' : Hol A p (fun y => u y i) := h (ContinuousLinearMap.proj i)
    exact (rep_value a').eval.symm.trans ((l _).symm.trans
      ((congrArg (X.residue x) (k i)).trans (base_val s x i)))
  obtain ⟨φ,m,b,c⟩ := substitute a h t
  refine ⟨q.comp φ,⟨fun z => (congrArg q (b z)).trans (e z),
    fun i => (congrArg q (c i)).trans (k i),?_⟩,fun r f hr =>
      ⟨(m r f hr).hol,congrArg q (value_eq (m r f hr)).symm⟩⟩
  intro r
  obtain ⟨f,w⟩ := represents r
  have p' : point (u p) = base s x := Subtype.ext t
  exact (l _).trans (((m r f w).eval).trans ((congrArg f p').trans w.eval.symm))

theorem at_exists (x : X) : ∃! θ, At s x θ := by
  obtain ⟨U,_,A,a,j,μ,H⟩ := X.presented x
  obtain ⟨u,t⟩ := lift_tuple s H
  obtain ⟨h,k⟩ := t.self_of_nhds
  obtain ⟨θ,b,_⟩ := at_of_chart s a (μ x) H.constants.self_of_nhds H.residue.self_of_nhds h k
  exact ⟨θ,b,fun ψ w => at_unique s ψ θ w b⟩

def germs (x : X) := (at_exists s x).exists.choose

theorem at_germs (x : X) : At s x (germs s x) := (at_exists s x).exists.choose_spec

theorem sections (x : X) (f : affine I → ℂ) (h : Hol (O I) (base s x) f) :
    SectionAt X.R x (fun y => germs s y (value (O I) (base s y) f)) := by
  obtain ⟨U,_,A,a,j,μ,H⟩ := X.presented x
  obtain ⟨u,t⟩ := lift_tuple s H
  have k : ∀ᶠ y in 𝓝 x, Hol A (j y) (fun z => f (point (u z))) ∧
      μ y (value A (j y) (fun z => f (point (u z)))) = germs s y (value (O I) (base s y) f) := by
    filter_upwards [H.constants,H.residue,t,((base s).hom.continuous.tendsto x).eventually
      (nearby h)] with y e l b w
    obtain ⟨θ,p,r⟩ := at_of_chart s a (μ y) e l b.1 b.2
    exact ⟨(r _ _ (rep_value w)).1,(r _ _ (rep_value w)).2.symm.trans
      (DFunLike.congr_fun (at_unique s _ _ p (at_germs s y)) _)⟩
  exact (H.sections _ k.self_of_nhds.1).congr (k.mono fun _ e => e.2)
end Coordinates
end Oka.Grauert.AnalyticSpace
