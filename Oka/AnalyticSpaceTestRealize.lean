module

public import Oka.AnalyticSpaceTestSupported
public import Oka.ArtinSquareNilpotence

/-! Realizing local Artin images by singleton closed analytic subspaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Normalize AnalyticGerm


namespace Infinitesimal
variable {W X Y Z : AnalyticSpace}

variable {x : X}

theorem realize (J : Ideal (X.LocalRing x)) (h : J ≠ ⊤) {n : ℕ}
    (l : maximal X.T x ^ n ≤ J) :
    ∃ (D : AnalyticSpace) (_ : Subsingleton D) (t : D) (i : D ⟶ X) (e : i.base t = x),
      ClosedImmersion i ∧ RingHom.ker (i.atPoint t e) = J := by
  let F := supported J l
  have k : F.locus = {x} := locus J l h
  have d : Subsingleton F.space := by
    constructor
    intro s t
    exact Subtype.ext ((show s.val = x from k.le s.property).trans
      (show t.val = x from k.le t.property).symm)
  let p : F.space := (⟨x,k.ge rfl⟩ : F.locus)
  exact ⟨F.space,d,p,F.inclusion,rfl,F.immersion,(F.kernel p).trans (at_center J)⟩

theorem embed {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (q : A →+* B) (u : A →+* C) (s : Function.Surjective q)
    (e : RingHom.ker q = RingHom.ker u) :
    ∃ v : B →+* C, Function.Injective v ∧ ∀ a, v (q a) = u a := by
  let v := q.liftOfSurjective s ⟨u,e.le⟩
  have l : ∀ a, v (q a) = u a :=
    fun a => DFunLike.congr_fun (RingHom.liftOfSurjective_comp q s ⟨u,e.le⟩) a
  refine ⟨v,?_,l⟩
  intro x y t
  obtain ⟨a,rfl⟩ := s x
  obtain ⟨b,rfl⟩ := s y
  rw [l,l] at t
  have w : a - b ∈ RingHom.ker q := by
    rw [e,RingHom.mem_ker,map_sub,t,sub_self]
  exact sub_eq_zero.mp ((map_sub q a b).symm.trans w)

theorem realize_map {C : Type} [CommRing C] [IsLocalRing C] [IsArtinianRing C]
    (θ : X.LocalRing x →+* C) (h : IsLocalHom θ) :
    ∃ (D : AnalyticSpace) (_ : Subsingleton D) (t : D) (q : X.LocalRing x →+* D.LocalRing t)
      (v : D.LocalRing t →+* C), Function.Surjective q ∧ Function.Injective v ∧
        (∀ a, v (q a) = θ a) ∧ ∀ z, q (X.scalarAt x z) = D.scalarAt t z := by
  obtain ⟨n,hn⟩ := ArtinSquare.kills_power θ h
  rw [← maximal_eq X.T X.atlas x] at hn
  obtain ⟨D,d,t,i,e,l,k⟩ := realize (RingHom.ker θ) (RingHom.ker_ne_top θ) hn
  have o := at_surjective (l.onto t) e
  obtain ⟨v,hv,w⟩ := embed (i.atPoint t e) θ o k
  exact ⟨D,d,t,i.atPoint t e,v,o,hv,w,at_scalar i t e⟩
end Infinitesimal
end Oka.Grauert.AnalyticSpace
