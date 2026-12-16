module

public import Oka.CutHadamard
public import Oka.CutTopology

/-! The Fréchet space of entire functions and the linear open map for division by the coordinates centered at a point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Montel
namespace Entire
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {I : Type} [Fintype I] {p : V}



abbrev domain (V : Type) [TopologicalSpace V] : Opens V := ⊤

abbrev algebra (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] :=
  manifold V (domain V)

abbrev Region (V : Type) [TopologicalSpace V] : Opens (domain V) := ⊤

abbrev E (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] :=
  Coeff (algebra V).R (Region V)

scoped instance localCompact (V : Type) [TopologicalSpace V] [LocallyCompactSpace V] :
    LocallyCompactSpace (domain V) := (domain V).isOpen.locallyCompactSpace

scoped instance context : Charts.Context (algebra V) := Charts.ofSmooth (Poly.smooth (domain V))
open scoped Charts

def point (v : V) : Region V := ⟨⟨v,trivial⟩,trivial⟩

def val (a : E V) (v : V) := (algebra V).ev (point v) a

omit [FiniteDimensional ℂ V] in
theorem ext {a b : E V} (h : ∀ v, val a v = val b v) : a = b :=
  (algebra V).ext fun p => h p.val.val

omit [FiniteDimensional ℂ V] [NormedSpace ℂ V] in
theorem cont_point : Continuous (point (V := V)) :=
  (continuous_id.subtype_mk _).subtype_mk _

theorem analytic (a : E V) (v : V) : AnalyticAt ℂ (val a) v := by
  have e : val a = functionOfSection (domain V) ⊤ (E := V) a :=
    funext fun x => (functionOfSection_value _ _ a (point x)).symm
  rw [e]
  exact functionOfSection_analytic _ _ a _ ⟨⟨v,trivial⟩,trivial,rfl⟩

def ofFun (f : V → ℂ) (hf : ∀ z, AnalyticAt ℂ f z) : E V :=
  sectionOfAnalytic (domain V) ⊤ f (fun x _ => hf x)

def germ (p : V) : E V →+* HolGerm V where
  toFun a := germAt (val a) p (analytic a p)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def constant : ℂ →+ E V where
  toFun z := ofFun _ (fun _ => analyticAt_const (v := z))
  map_zero' := ext fun _ => rfl
  map_add' _ _ := ext fun _ => rfl

theorem constant_cont : Continuous (constant (V := V)) := by
  apply (hol_emb (Poly.smooth (domain V)) ⊤).isEmbedding.continuous_iff.mpr
  apply continuous_pi
  intro K
  exact (show Continuous (fun x : ℂ => ContinuousMap.const K x) from by fun_prop)

open Cartan
def z (e : V ≃L[ℂ] (I → ℂ)) (p : V) (i : I) : E V :=
  ofFun _ (coord_hol e p i)

def assemble (e : V ≃L[ℂ] (I → ℂ)) (p : V) : ℂ × (I → E V) →+ E V where
  toFun a := constant a.1 + ∑ i, a.2 i * z e p i
  map_zero' := by simp
  map_add' := by
    intro a b
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
    abel

theorem surj (e : V ≃L[ℂ] (I → ℂ)) (p : V) : Function.Surjective (assemble e p) := by
  intro a
  obtain ⟨f,hf,he⟩ := entire_hadamard (p := p) e (analytic a)
  refine ⟨(val a p,fun i => ofFun _ (hf i)),ext fun x => ?_⟩
  change (algebra V).ev _ (constant _ + ∑ i, _ * _) = _
  rw [map_add,map_sum]
  simp only [map_mul]
  exact (eq_add_of_sub_eq' (he x)).symm

theorem cont (e : V ≃L[ℂ] (I → ℂ)) (p : V) : Continuous (assemble e p) := by
  change Continuous (fun a : ℂ × (I → E V) => constant a.1 + ∑ i, a.2 i * z e p i)
  have h : Continuous (constant (V := V)) := constant_cont
  fun_prop

end Entire

end Oka.Grauert.Cut
