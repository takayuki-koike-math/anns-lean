module

public import Oka.CutCylinder

/-! Extension from a graph by the previously proved Stein embedding and Oka–Cartan extension theorems. Only the dimension of local embeddings on the source open is bounded. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Montel Summation
variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] {A : Functions X} {U L : Opens X}
open Stein.Open
variable {I : Type} [Fintype I] {d : ℕ}
variable {s : Coeff A.R U} {k : L ≤ U} {x : Grid → Coeff A.R U}



/-- A realization of a cut in an affine cylinder, with pullback in both
variables and extension of regular functions from the graph. -/
structure Realization (s : Coeff A.R U) (k : L ≤ U) where
  n : ℕ
  j : U → Fin n → ℂ
  cont : Continuous j
  pull : ∀ {W : Opens X} (i : W ≤ U) (g : (Fin n → ℂ) → ℂ),
    (∀ p : W, AnalyticAt ℂ g (j (Opens.inclusion i p))) →
    ∃ a : Coeff A.R W, ∀ p : W, A.ev p a = g (j (Opens.inclusion i p))
  lift : ∃ f : (Fin n → ℂ) → ℂ, AnalyticOnNhd ℂ f univ ∧ ∀ p, f (j p) = A.ev p s
  extend : ∀ a : Coeff A.R L, ∃ F : (Fin n → ℂ) × ℂ → ℂ, AnalyticOnNhd ℂ F (tube (Fin n → ℂ)) ∧
    ∀ p : L, F (j (Opens.inclusion k p),A.ev (Opens.inclusion k p) s) = A.ev p a

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem graph_extend (h : OpenCut A s k) (t : I → (onOpen A U).Global)
    (c : (onOpen A U).Coordinates t ⊤) (a : Coeff A.R L)
    (ha : ∀ z, Second.AnalyticSetAt (range ((onOpen A U).tuple t)) z)
    (f : (I → ℂ) → ℂ) (hf : AnalyticOnNhd ℂ f univ)
    (he : ∀ p, f ((onOpen A U).tuple t p) = A.ev p s) :
    ∃ F : (I → ℂ) × ℂ → ℂ, AnalyticOnNhd ℂ F (tube (I → ℂ)) ∧
      ∀ p : L, F ((onOpen A U).tuple t (Opens.inclusion k p),A.ev (Opens.inclusion k p) s) =
        A.ev p a := by
  let B := onOpen A U
  let j := B.tuple t
  let e (p : L) := (j (Opens.inclusion k p),A.ev (Opens.inclusion k p) s)
  let S := graphSet (range j) f
  have es (p : L) : e p ∈ S :=
    ⟨mem_range_self _,he _,(h _).mp p.property⟩
  have se (y) (hy : y ∈ S) : ∃ p : L, e p = y := by
    rcases y with ⟨v,w⟩
    obtain ⟨⟨x,rfl⟩,hw,hv⟩ := hy
    have eq : A.ev x s = w := (he x).symm.trans hw
    refine ⟨⟨x.val,(h x).mpr (eq.symm ▸ hv)⟩,Prod.ext rfl eq⟩
  have inj : Function.Injective e := by
    intro x y hxy
    have hv := c.inj (show Opens.inclusion k x ∈ (⊤ : Opens U) from trivial)
      (show Opens.inclusion k y ∈ (⊤ : Opens U) from trivial) (congrArg Prod.fst hxy)
    exact Subtype.ext (congrArg (fun u : U => u.val) hv)
  let b := Function.extend e (fun p => A.ev p a) (fun _ => 0)
  have hb (p) : b (e p) = A.ev p a := inj.extend_apply _ _ _
  have loc : Cartan.LocalRestriction S b := by
    intro y hy
    obtain ⟨p,rfl⟩ := se y hy
    let x := Opens.inclusion k p
    obtain ⟨g,hg,hg'⟩ := c.repr x trivial (down U L) p.property (ρ A.R (Open.cut U L) a)
    refine ⟨g ∘ Prod.fst,hg.comp_of_eq (analyticAt_fst (p := e p)) rfl,?_⟩
    have hinv := c.inverse x trivial _ hg'
    filter_upwards [(continuous_fst.tendsto (e p)).eventually hinv] with z hz hs
    obtain ⟨q,rfl⟩ := se z hs
    rw [hb]
    have eq := hz (Opens.inclusion k q) trivial rfl q.property
    change A.ev _ (ρ A.R (Open.cut U L) a) = _ at eq
    rw [A.res] at eq
    exact eq.symm
  obtain ⟨F,hF,hF'⟩ := domain_extension_of_germs (tube_convex I)
    (show S ⊆ tube (I → ℂ) from fun _ hy => hy.2.2)
    (fun z hz => graph_analytic hz (ha _) (hf _ trivial)) loc
  exact ⟨F,hF,fun p => (hF' (es p)).trans (hb p)⟩

theorem realization (h : OpenCut A s k) (H : SteinOpen A U)
    (D : EmbeddingDimensionLE (onOpen A U) d) : Nonempty (Realization s k) := by
  let _ := U.isOpen.locallyCompactSpace
  obtain ⟨t,_,c,ha,he⟩ := IsStein.closed_embedding H D
  obtain ⟨f,hf,hv⟩ := he (ρ A.R (up_le U) s)
  have eq (p : U) : f ((onOpen A U).tuple t p) = A.ev p s := by
    rw [hv]
    exact A.res (up_le U) _ _
  refine ⟨⟨_,_,(onOpen A U).tuple_cont t,?_,⟨f,hf,eq⟩,fun a =>
    graph_extend h t c a ha f hf eq⟩⟩
  intro W i g hg
  obtain ⟨b,hb⟩ := IsStein.calculus H t (down U W) g (fun x hx => hg ⟨x.val,hx⟩)
  exact ⟨ρ A.R (down_le U i) b,fun p => (A.res (down_le U i) p b).trans
    (hb ⟨Opens.inclusion i p,p.property⟩)⟩

end Oka.Grauert.Cut
