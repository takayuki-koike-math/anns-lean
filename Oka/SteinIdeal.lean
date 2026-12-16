module

public import Oka.SteinCoherence
public import Oka.LocalGeneration

/-! The full ideal of a closed analytic subset of an abstract reduced Stein space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {S : Set X}


/-- Locally cut out by a finite family of sections, at every point of X. -/
def AnalyticSubset (A : Functions X) (S : Set X) :=
  ∀ p : X, ∃ U : Opens X, p ∈ U ∧ ∃ (n : ℕ) (g : Fin n → Coeff A.R U),
    ∀ x : U, x.val ∈ S ↔ ∀ i, A.ev x (g i) = 0

theorem AnalyticSubset.closed (h : AnalyticSubset A S) : IsClosed S := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨U,hu,n,g,he⟩ := h p
  obtain ⟨i,hi⟩ := not_forall.mp (fun t => hp ((he ⟨p,hu⟩).mpr t))
  have hn := (A.cont (g i)).continuousAt.eventually_ne hi
  rw [Topology.IsInducing.subtypeVal.nhds_eq_comap,eventually_comap] at hn
  filter_upwards [hn,U.isOpen.mem_nhds hu] with x hx hxU hxs
  exact hx ⟨x,hxU⟩ rfl ((he ⟨x,hxU⟩).mp hxs i)

theorem AnalyticSubset.image (h : AnalyticSubset A S) [Fintype I] {s : I → A.Global}
    (hc : A.Coordinates s U) (hp : p ∈ U) :
    Second.AnalyticSetAt (A.tuple s '' ((U : Set X) ∩ S)) (A.tuple s p) := by
  obtain ⟨W,hw,n,g,he⟩ := h p
  choose f hf heq using fun i => hc.repr p hp W hw (g i)
  obtain ⟨m,b,hb,hm⟩ := (hc.image U le_rfl p hp).cuts f hf
  refine ⟨m,b,hb,?_⟩
  filter_upwards [hm,hc.inverse p hp _
    ((show ∀ᶠ x in 𝓝 p, x ∈ W from W.isOpen.mem_nhds hw).and
      (eventually_all.mpr heq))] with z hz ht
  rw [← hz]
  constructor
  · rintro ⟨x,⟨hx,hS⟩,rfl⟩
    obtain ⟨hw',h'⟩ := ht x hx rfl
    exact ⟨⟨x,hx,rfl⟩,fun i => (h' i hw').symm.trans ((he ⟨x,hw'⟩).mp hS i)⟩
  · rintro ⟨⟨x,hx,rfl⟩,hg⟩
    obtain ⟨hw',h'⟩ := ht x hx rfl
    exact ⟨x,⟨hx,(he ⟨x,hw'⟩).mpr (fun i => (h' i hw').trans (hg i))⟩,rfl⟩

abbrev Functions.unit (A : Functions X) := SheafOfModules.unit A.R

def Functions.vanishes (A : Functions X) (S : Set X) {W : Opens X} (s : Coeff A.R W) :=
  ∀ x : W, x.val ∈ S → A.ev x s = 0

def Functions.ideal (A : Functions X) (S : Set X) : A.unit.Submodule where
  obj U := {
    carrier := {s | A.vanishes (W := U.unop) S s}
    zero_mem' := fun x _ => map_zero (A.ev x)
    add_mem' := by
      intro s t hs ht x hx
      exact (map_add (A.ev x) s t).trans ((congrArg₂ (· + ·) (hs x hx) (ht x hx)).trans (add_zero _))
    smul_mem' := by
      intro c s hs x hx
      exact (map_mul (A.ev x) c s).trans ((congrArg (A.ev x c * ·) (hs x hx)).trans (mul_zero _)) }
  map := by
    intro U W j s hs x hx
    exact (A.res j.unop.le x s).trans (hs _ hx)
  isSheaf := by
    intro U s hs x hx
    obtain ⟨V,i,hi,hxV⟩ := hs x x.property
    exact (A.res i.le ⟨x,hxV⟩ s).symm.trans (hi ⟨x,hxV⟩ hx)

abbrev Functions.vanishingIdeal (A : Functions X) (S : Set X) :=
  (A.ideal S).toSheafOfModules


theorem IsStein.ideal_finite (H : IsStein A) (h : AnalyticSubset A S) :
    (A.vanishingIdeal S).IsFiniteType := by
  apply Thickening.finite_of
  intro p
  obtain ⟨I,fi,s,U,hp,hc⟩ := H.coordinates p
  obtain ⟨n,g,ha,hv,hg⟩ := Second.okaII _ _ _ (h.image hc hp)
  have he := (A.tuple_cont s).tendsto p
  obtain ⟨B,hB,ho,hp'⟩ := mem_nhds_iff.mp
    ((show ∀ᶠ x in 𝓝 p, x ∈ U from U.isOpen.mem_nhds hp).and
      (he.eventually ((eventually_all.mpr fun i => (ha i).eventually_analyticAt).and (hv.and hg))))
  let V : Opens X := ⟨B,ho⟩
  have k : V ≤ U := fun _ hx => (hB hx).1
  choose a hea using fun i => H.calculus s V (g i) (fun _ hx => (hB hx).2.1 i)
  let b (i : Fin n) : Sec (A.vanishingIdeal S) V :=
    ⟨a i,show A.vanishes S (a i) from fun x hx =>
      (hea i x).trans ((hB x.property).2.2.1 ⟨x,⟨k x.property,hx⟩,rfl⟩ i)⟩
  refine ⟨V,hp',Fin n,inferInstance,b,?_⟩
  intro W j t q hq
  let u : Coeff A.R W := t.val
  have ht : A.vanishes S u := t.property
  obtain ⟨f,hf,hef⟩ := hc.repr q (k (j hq)) W hq u
  have hzero : ∀ᶠ z in 𝓝 (A.tuple s q), z ∈ A.tuple s '' ((U : Set X) ∩ S) → f z = 0 := by
    filter_upwards [hc.inverse q (k (j hq)) _
      ((show ∀ᶠ y in 𝓝 q, y ∈ W from W.isOpen.mem_nhds hq).and hef)] with z hz
    rintro ⟨y,⟨hy,hs⟩,rfl⟩
    obtain ⟨hw,hy'⟩ := hz y hy rfl
    exact (hy' hw).symm.trans (ht ⟨y,hw⟩ hs)
  obtain ⟨c,hd,hec⟩ := (hB (j hq)).2.2.2 f hf hzero
  obtain ⟨C,hC,hCo,hq'⟩ := mem_nhds_iff.mp
    ((show ∀ᶠ y in 𝓝 q, y ∈ W from W.isOpen.mem_nhds hq).and
      (hef.and (((A.tuple_cont s).tendsto q).eventually
        (hec.and (eventually_all.mpr (fun i => (hd i).eventually_analyticAt))))))
  let T : Opens X := ⟨C,hCo⟩
  have l : T ≤ W := fun _ hx => (hC hx).1
  choose d hed using fun i => H.calculus s T (c i) (fun _ hx => (hC hx).2.2.2 i)
  refine ⟨T,l,hq',(Submodule.mem_span_range_iff_exists_fun _).mpr ⟨d,?_⟩⟩
  apply Subtype.ext
  change (∑ i, d i • rst (A.vanishingIdeal S) (l.trans j) (b i)).val = _
  rw [Submodule.coe_sum]
  change (∑ i, d i * ρ A.R (l.trans j) (a i)) = ρ A.R l u
  apply A.ext
  intro x
  rw [map_sum,A.res,(hC x.property).2.1 (l x.property),(hC x.property).2.2.1]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,A.res,hed,hea]

variable [LocallyCompactSpace X] [SigmaCompactSpace X]

theorem IsStein.ideal_coherent (H : IsStein A) (h : AnalyticSubset A S) :
    Coherent A.R (A.vanishingIdeal S) :=
  coherent_of_mono A.R (A.ideal S).ι (H.ideal_finite h) H.structure_coherent

end Oka.Stein
