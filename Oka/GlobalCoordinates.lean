module

public import Oka.SteinSpace

/-! The graph construction and finite selection of global coordinates near compact sets. -/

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


variable [Fintype I] [Fintype J] {s : I → A.Global} {t : J → A.Global}

def project (e : I → J) : (J → ℂ) →L[ℂ] (I → ℂ) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (e i))

theorem Functions.Coordinates.more (h : A.Coordinates s U)
    (e : I → J) (he : ∀ i, t (e i) = s i) : A.Coordinates t U := by
  let P := project e
  have hp (x : X) : P (A.tuple t x) = A.tuple s x :=
    funext fun i => congrArg (fun f => A.val f x) (he i)
  constructor
  · intro x hx y hy hxy
    exact h.inj hx hy (by rw [← hp,← hp y,hxy])
  · intro x hx B hB
    have hb := h.inverse _ hx B hB
    have hk : Tendsto P (𝓝 (A.tuple t x)) (𝓝 (A.tuple s x)) := hp x ▸ P.continuous.tendsto _
    filter_upwards [hk.eventually hb] with z hz y hy hh
    exact hz y hy ((hp y).symm.trans (congrArg P hh))
  · intro W i x hx
    obtain ⟨n,f,hf,hm⟩ := h.image W i x hx
    choose g hg hg' using fun j => h.repr x (i hx) ⊤ trivial (t j)
    have hv : ∀ᶠ y in 𝓝 x, ∀ j, A.tuple t y j = g j (A.tuple s y) :=
      eventually_all.mpr fun j => (hg' j).mono fun y hy => hy trivial
    have hh := h.inverse _ (i hx) _ hv
    let H : Fin n ⊕ J → (J → ℂ) → ℂ := Sum.elim
      (fun k z => f k (P z)) (fun j z => z j - g j (P z))
    apply join_equations H
    · rintro (k|j)
      · exact (hf k).comp_of_eq (P.analyticAt _) (hp x)
      · exact ((ContinuousLinearMap.proj j : (J → ℂ) →L[ℂ] ℂ).analyticAt _).sub
          ((hg j).comp_of_eq (P.analyticAt _) (hp x))
    · have hk : Tendsto P (𝓝 (A.tuple t x)) (𝓝 (A.tuple s x)) := hp x ▸ P.continuous.tendsto _
      filter_upwards [hk.eventually (hm.and hh)] with z hz
      constructor
      · rintro ⟨y,hy,rfl⟩ (k|j)
        · exact hz.1.mp ⟨y,hy,(hp y).symm⟩ k
        · exact sub_eq_zero.mpr ((hz.2 y (i hy) (hp y).symm j).trans
            (congrArg (g j) (hp y).symm))
      · intro hu
        obtain ⟨y,hy,ey⟩ := hz.1.mpr (fun k => hu (.inl k))
        refine ⟨y,hy,funext (fun j => ?_)⟩
        exact (hz.2 y (i hy) ey j).trans ((congrArg (g j) ey).trans
          (sub_eq_zero.mp (hu (.inr j))).symm)
  · intro x hx W hw b
    obtain ⟨g,hg,hg'⟩ := h.repr x hx W hw b
    refine ⟨g ∘ P,hg.comp_of_eq (P.analyticAt _) (hp x),?_⟩
    filter_upwards [hg'] with y hy h using (hy h).trans (congrArg g (hp y).symm)

theorem Ready.more {K : Set X} (h : Ready s K)
    (e : I → J) (he : ∀ i, t (e i) = s i) : Ready t K := by
  constructor
  · intro x hx y hy hxy
    apply h.1 hx hy
    funext i
    change A.val (s i) x = A.val (s i) y
    rw [← he]
    exact congrFun hxy (e i)
  · intro x hx
    obtain ⟨U,hu,hU⟩ := h.2 x hx
    exact ⟨U,hu,hU.more e he⟩

theorem IsStein.ready (H : IsStein A) {K : Set X} (hK : IsCompact K) :
    ∃ (J : Type) (_ : Fintype J) (t : J → A.Global), Ready t K := by
  choose I fi s U hu hc using H.coordinates
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover (fun x => (U x : Set X)) (fun _ => (U _).isOpen)
    (fun x _ => mem_iUnion.mpr ⟨x,hu x⟩)
  let B := ⋃ x : S, (U x.val : Set X) ×ˢ (U x.val : Set X)
  let C := (K ×ˢ K) \ B
  have hC : IsCompact C := (hK.prod hK).diff
    (isOpen_iUnion fun x => (U x.val).isOpen.prod (U x.val).isOpen)
  have cov (x : X) (hx : x ∈ K) : ∃ k : S, x ∈ U k.val := by
    obtain ⟨k,hk,hxk⟩ := mem_iUnion₂.mp (hS hx)
    exact ⟨⟨k,hk⟩,hxk⟩
  let F := fun (g : A.Global) => {q : X × X | A.val g q.1 ≠ A.val g q.2}
  have ho (g : A.Global) : IsOpen (F g) :=
    isOpen_ne_fun ((A.continuous g).comp continuous_fst) ((A.continuous g).comp continuous_snd)
  have hcov : C ⊆ ⋃ g, F g := by
    rintro ⟨x,y⟩ ⟨⟨hx,_⟩,h⟩
    obtain ⟨k,hk⟩ := cov x hx
    have hn : x ≠ y := by
      rintro rfl
      exact h (mem_iUnion.mpr ⟨k,hk,hk⟩)
    exact mem_iUnion.mpr (H.separate _ _ hn)
  obtain ⟨T,hT⟩ := hC.elim_finite_subcover F ho hcov
  let : ∀ x : S, Fintype (I x.val) := fun x => fi _
  let t : (Σ x : S, I x.val) ⊕ T → A.Global := Sum.elim (fun r => s r.1.val r.2) (fun g => g.val)
  have hl (x : S) : A.Coordinates t (U x.val) :=
    (hc x.val).more (fun j => .inl ⟨x,j⟩) (fun _ => rfl)
  refine ⟨_,inferInstance,t,?_,?_⟩
  · intro x hx y hy he
    by_cases h : (x,y) ∈ B
    · obtain ⟨k,hk⟩ := mem_iUnion.mp h
      exact (hl k).inj hk.1 hk.2 he
    obtain ⟨g,hg,hg'⟩ := mem_iUnion₂.mp (hT (show (x,y) ∈ C from ⟨⟨hx,hy⟩,h⟩))
    exact (hg' (congrFun he (.inr ⟨g,hg⟩))).elim
  · intro x hx
    obtain ⟨k,hk⟩ := cov x hx
    exact ⟨U k.val,hk,hl k⟩

end Oka.Stein
