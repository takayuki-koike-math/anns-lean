module

public import ANNSUedaBridge.FormalIVGermGenerators

/-! # ANNS IV.2.14. Colon by one germ and finite systems of relations -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

namespace Frisch
variable {R : LocRingSpC} {K : Set R.space} {x y : R.space}
variable {U V W : Opens R.space} {m n : ℕ} {I : Type}

def multiplyBack {A : Type} [CommRing A] (D : Ideal A) (a : A) : Ideal A :=
  Submodule.comap (LinearMap.mulRight A a) D

theorem mem_multiplyBack {A : Type} [CommRing A] (D : Ideal A) (a u : A) :
    u ∈ multiplyBack D a ↔ u * a ∈ D := Iff.rfl

/-- Projection of the relations on (a,s) onto their first coordinate. -/
theorem projection {A : Type} [CommRing A] [Fintype I] (s : Fin m → A) (a : A)
    (v : I → Fin (m+1) → A) (h : Generates (Fin.cons a s) v) :
    multiplyBack (Ideal.span (range s)) a = Ideal.span (range fun i => v i 0) := by
  refine le_antisymm (fun z hz => ?_) (Ideal.span_le.mpr ?_)
  · rw [mem_multiplyBack] at hz
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp
      ((Ideal.span (range s)).neg_mem hz)
    have e : ∑ i, (Fin.cons z c : Fin (m+1) → A) i * (Fin.cons a s : Fin (m+1) → A) i = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      exact add_eq_zero_iff_eq_neg.mpr (by simpa only [neg_neg,smul_eq_mul] using
        (congrArg Neg.neg hc).symm)
    obtain ⟨b,t⟩ := h.spans _ e
    exact (Submodule.mem_span_range_iff_exists_fun A).mpr ⟨b,t 0⟩
  · rintro _ ⟨i,rfl⟩
    change v i 0 * a ∈ Ideal.span (range s)
    have g := h.relations i
    rw [Fin.sum_univ_succ] at g
    simp only [Fin.cons_zero,Fin.cons_succ,add_eq_zero_iff_eq_neg] at g
    rw [g]
    exact neg_mem (sum_mem fun j _ =>
      Ideal.mul_mem_left _ _ (Ideal.subset_span (mem_range_self j)))

def colon (D : Ideals R) (a : Family R) : Ideals R :=
  fun y => multiplyBack (D y) (a y)

def enlarge (D : Ideals R) (a : Family R) : Ideals R :=
  fun y => D y ⊔ Ideal.span {a y}

variable {D : Ideals R} {a : Family R}

theorem FiniteNear.enlarge (d : FiniteNear D x) (g : Regular a x) :
    FiniteNear (Frisch.enlarge D a) x := by
  obtain ⟨m,b,h,e⟩ := d
  let c : Fin (m+1) → Family R := Fin.cons a b
  have t (i : Fin (m+1)) : Regular (c i) x :=
    Fin.cases g h i
  refine ⟨m+1,c,t,?_⟩
  filter_upwards [e] with y hy
  have r : range (fun i => c i y) = range (fun i => b i y) ∪ {a y} := by
    ext u
    constructor
    · rintro ⟨i,rfl⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Or.inr rfl
      · exact Or.inl ⟨j,rfl⟩
    · rintro (⟨i,rfl⟩|rfl)
      · exact ⟨i.succ,rfl⟩
      · exact ⟨0,rfl⟩
  rw [Frisch.enlarge,hy,bundle,bundle,r,Ideal.span_union]

theorem FiniteNear.colon (h : IsComplexSpace R) (d : FiniteNear D x) (g : Regular a x) :
    FiniteNear (Frisch.colon D a) x := by
  obtain ⟨m,b,p,e⟩ := d
  let c : Fin (m+1) → Family R := Fin.cons a b
  have t (i : Fin (m+1)) : Regular (c i) x := Fin.cases g p i
  obtain ⟨U,u,s,k⟩ := on_tuple t
  obtain ⟨V,l,v,J,f,F,rel⟩ := local_relations h.coherent s u
  let z (j : J) := ofSection (F j 0)
  obtain ⟨n,r,t',e'⟩ := bundle_finite (a := z) (fun _ => ofSection_regular _ v)
  refine ⟨n,r,t',?_⟩
  filter_upwards [V.isOpen.mem_nhds v,e,e'] with y hy ey ee
  refine Eq.trans ?_ ee
  have eq : (fun i => germAt R (l hy) (s i)) =
      (Fin.cons (a y) (fun i => b i y) : Fin (m+1) → LocalRing R y) := by
    funext i
    rw [← k y (l hy)]
    exact Fin.cases rfl (fun _ => rfl) i
  have w := rel y hy
  rw [eq] at w
  rw [Frisch.colon,ey,bundle,bundle,projection _ _ _ w]
  exact congrArg Ideal.span (congrArg Set.range (funext fun j => (ofSection_apply (F j 0) hy).symm))

end Frisch

end ANNS.ChapterIV.SteinLimit
