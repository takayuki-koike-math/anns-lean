module

public import Oka.SteinSubspaceSheaf
public import Oka.EmbeddingDimension

/-! Stability of the Stein axioms under passage to closed analytic subsets. -/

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
variable {Y Z : Opens S}


theorem Functions.ambient (Y : Opens S) : ∃ W : Opens X, ∀ y : S, y.val ∈ W ↔ y ∈ Y := by
  obtain ⟨V,hv,he⟩ := isOpen_induced_iff.mp Y.isOpen
  exact ⟨⟨V,hv⟩,fun y => show y ∈ Subtype.val ⁻¹' V ↔ _ from by rw [he]; rfl⟩

theorem Functions.induced_coordinates [Fintype I] {s : I → A.Global} (h : AnalyticSubset A S)
    (hc : A.Coordinates s U) {b : I → (A.induced S).Global}
    (he : ∀ y : S, (A.induced S).tuple b y = A.tuple s y.val) :
    (A.induced S).Coordinates b
      ⟨Subtype.val ⁻¹' U,U.isOpen.preimage continuous_subtypeVal⟩ := by
  constructor
  · intro x hx y hy e
    rw [he,he] at e
    exact Subtype.ext (hc.inj hx hy e)
  · intro x hx P hp
    rw [he]
    rw [Topology.IsInducing.subtypeVal.nhds_eq_comap,eventually_comap] at hp
    filter_upwards [hc.inverse _ hx _ hp] with z hz y hy ey
    exact hz y hy ((he y).symm.trans ey) y rfl
  · intro Y k x hx
    obtain ⟨W,hw⟩ := ambient Y
    have heq : (A.induced S).tuple b '' (Y : Set S) =
        A.tuple s '' ((↑(U ⊓ W) : Set X) ∩ S) := by
      ext z
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨y,⟨⟨k hy,(hw _).mpr hy⟩,y.property⟩,(he y).symm⟩
      · rintro ⟨y,⟨hy,hS⟩,rfl⟩
        exact ⟨⟨y,hS⟩,(hw _).mp hy.2,he _⟩
    rw [heq,he]
    exact h.image (hc.restrict inf_le_left) ⟨k hx,(hw _).mpr hx⟩
  · intro x hx Y hy a
    obtain ⟨Z,i,hz,W,k,c,ha⟩ := Induced.rep (A := A) (Y := Y) a x hy
    obtain ⟨g,hg,heq⟩ := hc.repr _ hx W (k ⟨x,hz⟩) c
    refine ⟨g,by rw [he]; exact hg,?_⟩
    filter_upwards [Z.isOpen.mem_nhds hz,(continuous_subtypeVal.tendsto x).eventually heq]
      with y hy' h' hy''
    rw [he]
    exact (ha ⟨y,hy'⟩).symm.trans (h' (k ⟨y,hy'⟩))

variable [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]

theorem IsStein.induced_calculus (H : IsStein A) (h : AnalyticSubset A S) :
    (A.induced S).Calculus := by
  intro I fi s Y g hg
  choose t ht using fun i => H.induced_lift h (s i)
  have he (x : S) : A.tuple t x.val = (A.induced S).tuple s x := funext fun i => ht i x
  let V : Opens X :=
    ⟨{x | AnalyticAt ℂ g (A.tuple t x)},isOpen_iff_mem_nhds.mpr
      (fun x hx => ((A.tuple_cont t).tendsto x).eventually
        (show AnalyticAt ℂ g (A.tuple t x) from hx).eventually_analyticAt)⟩
  have hY (x : Y) : x.val.val ∈ V := by
    change AnalyticAt ℂ g (A.tuple t x.val.val)
    rw [he]
    exact hg x x.property
  obtain ⟨b,hb⟩ := H.calculus t V g (fun _ hx => hx)
  let a : Induced.algebra A S Y := ⟨fun x => A.ev ⟨x.val.val,hY x⟩ b,
    TopCat.PrelocalPredicate.sheafifyOf (P := Induced.pre A S) ⟨V,hY,b,fun _ => rfl⟩⟩
  exact ⟨a,fun x => (hb ⟨_,hY x⟩).trans (congrArg g (he x))⟩

theorem IsStein.induced (H : IsStein A) (h : AnalyticSubset A S) :
    IsStein (A.induced S) := by
  refine ⟨H.convex_of_closed h.closed.isClosedEmbedding_subtypeVal (A.restrict_to S),
    ?_,?_,H.induced_calculus h⟩
  · intro x y hxy
    obtain ⟨a,ha⟩ := H.separate x y (fun e => hxy (Subtype.ext e))
    obtain ⟨b,hb⟩ := A.restrict_to S a
    exact ⟨b,by rw [hb,hb]; exact ha⟩
  · intro x
    obtain ⟨I,fi,s,U,hx,hc⟩ := H.coordinates x
    choose b hb using fun i => A.restrict_to S (s i)
    exact ⟨I,fi,b,_,hx,Functions.induced_coordinates h hc (fun y => funext fun i => hb i y)⟩


theorem IsStein.induced_cartan (H : IsStein A) (h : AnalyticSubset A S)
    {M : SheafOfModules.{0} (A.induced S).R} (hm : Coherent (A.induced S).R M) :
    Epi (M.freeHomEquiv.symm (id : M.sections → M.sections)) ∧
      ∀ q : ℕ, 0 < q → Subsingleton (((SheafOfModules.toSheaf _).obj M).H q) := by
  let := h.closed.sigmaCompactSpace
  let := h.closed.isLocallyClosed.locallyCompactSpace
  exact ⟨(H.induced h).theoremA hm,fun _ hq => (H.induced h).theoremB hm hq⟩

end Oka.Stein
