module

public import ANNSUedaBridge.FormalIVGermFamily

/-! # ANNS IV.2.14. Finite presentations for ideals varying near a point -/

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

def bundle (a : I → Family R) : Ideals R :=
  fun x => Ideal.span (range fun i => a i x)

def FiniteNear (D : Ideals R) (x : R.space) : Prop :=
  ∃ (m : ℕ) (a : Fin m → Family R), (∀ i, Regular (a i) x) ∧ ∀ᶠ y in 𝓝 x, D y = bundle a y

theorem bundle_mem (a : I → Family R) (x : R.space) (i : I) :
    a i x ∈ bundle a x :=
  Ideal.subset_span (mem_range_self i)

theorem bundle_near [Fintype I] {a : I → Family R} {f : Family R}
    (h : ∀ i, Regular (a i) x) (g : Regular f x) (e : f x ∈ bundle a x) :
    ∀ᶠ y in 𝓝 x, f y ∈ bundle a y := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun (LocalRing R x)).mp e
  choose b k l using fun i => realize (c i)
  let t := ∑ i, b i * a i
  have ht : Regular t x := regular_sum (fun i => (k i).mul (h i)) _
  have eq : t x = f x := by
    simp only [t,Finset.sum_apply,Pi.mul_apply,l]
    exact hc
  filter_upwards [ht.near_eq g eq] with y hy
  rw [← hy]
  simp only [t,Finset.sum_apply,Pi.mul_apply]
  exact sum_mem fun i _ => Ideal.mul_mem_left _ _ (bundle_mem a y i)

theorem bundle_finite [Fintype I] {a : I → Family R} (h : ∀ i, Regular (a i) x) :
    FiniteNear (bundle a) x := by
  let e := (Fintype.equivFin I).symm
  refine ⟨_,a ∘ e,fun j => h _,Eventually.of_forall fun y => ?_⟩
  unfold bundle
  exact congrArg Ideal.span (e.surjective.range_comp (fun i => a i y)).symm

namespace FiniteNear
variable {D E : Ideals R}

theorem eventually (d : FiniteNear D x) : ∀ᶠ y in 𝓝 x, FiniteNear D y := by
  obtain ⟨m,a,h,e⟩ := d
  filter_upwards [eventually_all.mpr (fun i => (h i).eventually),
    eventually_eventually_nhds.mpr e] with y hy he
  exact ⟨m,a,hy,he⟩

theorem member (d : FiniteNear D x) {f : Family R} (h : Regular f x) (e : f x ∈ D x) :
    ∀ᶠ y in 𝓝 x, f y ∈ D y := by
  obtain ⟨m,a,g,l⟩ := d
  rw [l.self_of_nhds] at e
  filter_upwards [l,bundle_near g h e] with y ey by'
  rwa [ey]

theorem le_of_stalk (d : FiniteNear D x) (e : FiniteNear E x) (l : D x ≤ E x) :
    ∀ᶠ y in 𝓝 x, D y ≤ E y := by
  obtain ⟨m,a,g,t⟩ := d
  rw [t.self_of_nhds] at l
  filter_upwards [t,eventually_all.mpr (fun i => e.member (g i) (l (bundle_mem a x i)))]
    with y hy b
  rw [hy]
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  exact b i

theorem eq_of_stalk (d : FiniteNear D x) (e : FiniteNear E x) (l : D x = E x) :
    ∀ᶠ y in 𝓝 x, D y = E y :=
  ((d.le_of_stalk e l.le).and (e.le_of_stalk d l.ge)).mono fun _ t => le_antisymm t.1 t.2

theorem equations (d : FiniteNear D x) :
    ∃ (U : Opens R.space), x ∈ U ∧ ∃ (m : ℕ) (s : Fin m → Ringed.Sections R.space U),
      ∀ y (hy : y ∈ U), D y = generatedAt (R := R) s hy := by
  obtain ⟨m,a,h,e⟩ := d
  obtain ⟨U,u,b,k⟩ := on_tuple h
  obtain ⟨W,w,t,g⟩ := mem_nhds_iff.mp e
  let V : Opens R.space := U ⊓ ⟨W,t⟩
  let j : V ≤ U := inf_le_left
  refine ⟨V,⟨u,g⟩,m,shrinkTuple j b,fun y hy => ?_⟩
  have z : D y = bundle a y := w hy.2
  rw [z,generatedAt_shrink]
  exact congrArg Ideal.span (congrArg Set.range (funext (k y hy.1)))
end FiniteNear

end Frisch

end ANNS.ChapterIV.SteinLimit
