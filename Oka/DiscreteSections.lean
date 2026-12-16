module

public import Oka.QuotientValues
public import Oka.DiscreteAnalytic
public import Oka.CohomologyCompute

/-! The reduced quotient on a closed discrete set is flasque. All functions on the set arise as global quotient sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Remmert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {E : Set X} {p : X} {U V W : Opens X}
open Cartan


theorem quotient_glue_locally (a : Atlas A) (f : X → ℂ)
    (h : ∀ p : X, ∃ c, ∀ᶠ x in 𝓝 p, x ∈ E → f x = c) :
    ∃ s : Sec (QuotientSheaf A E) ⊤, ∀ x : (⊤ : Opens X), ∀ hx : x.val ∈ E,
      value x hx s = f x := by
  let m := quotientMap A E
  choose c hc using h
  choose D hd ho hp using fun p => mem_nhds_iff.mp (hc p)
  let W (p : X) : Opens X := ⟨D p,ho p⟩
  let t (p : X) : Sec (QuotientSheaf A E) (W p) :=
    action m _ (ρ A.R le_top (a.scalars (c p)))
  have ht (p : X) (x : W p) (hx : x.val ∈ E) : value x hx (t p) = f x := by
    unfold t m
    rw [value_map,A.res,a.ev_scalars]
    exact (hd p x.property hx).symm
  have he (i j : X) (V : Opens X) (k : V ≤ W i) (l : V ≤ W j) :
      rst _ k (t i) = rst _ l (t j) := by
    apply values_ext
    intro x hx
    rw [value_res,value_res,ht,ht]
  obtain ⟨s,hs⟩ := rr_glue (under (QuotientSheaf A E)) W (fun _ => le_top)
    (fun x _ => ⟨x,hp x⟩) t he
  refine ⟨s,fun x hx => ?_⟩
  let q : W x.val := ⟨x.val,hp x⟩
  exact (value_res (A := A) le_top q hx s).symm.trans
    ((congrArg (value q hx) (show rst _ le_top s = t x.val from hs _)).trans (ht x q hx))

/-- Each point of the ambient space has a neighbourhood containing at most
one point of the prescribed subset, equal to its centre if present. -/
def Isolated (E : Set X) : Prop := ∀ p : X, ∀ᶠ x in 𝓝 p, x ∈ E → x = p

theorem quotient_sections (a : Atlas A) (h : Isolated E) (f : E → ℂ) :
    ∃ s : Sec (QuotientSheaf A E) ⊤, ∀ x : E, value ⟨x.val,trivial⟩ x.property s = f x := by
  let u (x : X) := if hx : x ∈ E then f ⟨x,hx⟩ else 0
  obtain ⟨s,hs⟩ := quotient_glue_locally (E := E) a u (fun p =>
    ⟨u p,(h p).mono fun x hx he => congrArg u (hx he)⟩)
  refine ⟨s,fun x => (hs ⟨x.val,trivial⟩ x.property).trans ?_⟩
  simp only [u,dite_eq_left x.property]

theorem quotient_flasque (a : Atlas A) (h : Isolated E) :
    TopCat.Sheaf.IsFlasque (under (QuotientSheaf A E)) where
  epi {_ _} i := by
    apply (AddCommGrpCat.epi_iff_surjective _).mpr
    suffices e : ∀ {U V : Opens X} (j : V ≤ U) (s : Sec (QuotientSheaf A E) V),
        ∃ t, rst (QuotientSheaf A E) j t = s from e i.unop.le
    intro U V j s
    let f (x : E) := if hx : x.val ∈ V then value ⟨x.val,hx⟩ x.property s else 0
    obtain ⟨t,ht⟩ := quotient_sections a h f
    refine ⟨rst _ le_top t,values_ext _ _ ?_⟩
    intro x hx
    rw [rst_rst,value_res,ht ⟨x.val,hx⟩]
    exact dite_eq_left x.property

theorem quotient_acyclic (a : Atlas A) (h : Isolated E) (n : ℕ) :
    Subsingleton ((under (QuotientSheaf A E)).H (n+1)) :=
  flasque_acyclic n (quotient_flasque a h)

end Oka.Grauert.Remmert
