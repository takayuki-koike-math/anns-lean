module

public import ANNSUedaBridge.FormalClosedDirect

/-! # ANNS IV.2.17. Identifying the module kernel with the ideal of equations -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

namespace ClosedFormal
open JetStage

open FormalSpace.Completed ModuleTower Cartier.Pullback
variable {S T : LocRingSpC} {M N : Sh R}

open TopCat.Presheaf

theorem read_kernel (f : S ⟶ R) (x : R.space) (z : LocalRing R x) :
    readStalk f x z = 0 ↔ (stalkFunctor CommRingCat (X:=R.space.toTopCat) x).map f.val.c z = 0 := by
  rw [RingQuotient.germ_kernel]
  constructor
  · intro hz
    obtain ⟨B,b,s,rfl⟩ := R.space.presheaf.exists_germ_eq z
    let v : Coherence.Sec (direct f) B := f.val.c.app (op B) s
    have t : atGerm (direct f) b v = atGerm (direct f) b 0 :=
      (read_germ f b s).symm.trans (hz.trans (map_zero _).symm)
    obtain ⟨A,a,i,j,e⟩ := Coherence.agree_near b b v 0 t
    refine ⟨A,a,R.space.presheaf.map (homOfLE i).op s,?_,
      R.space.presheaf.germ_res_apply (homOfLE i) x a s⟩
    exact (ConcreteCategory.congr_hom (f.val.c.naturality (homOfLE i).op) s).trans
      (e.trans (Oka.Transfer.rst_zero (direct f) j))
  rintro ⟨B,b,t,h,rfl⟩
  exact (read_germ f b t).trans ((congrArg (atGerm (direct f) b) h).trans (map_zero _))

theorem read_at {f : S ⟶ R} (h : ClosedEmbedding.Presentation f)
    (p : S.space) (a : LocalRing R (f.val.base p)) :
    readStalk f (f.val.base p) a = 0 ↔ f.val.stalkMap p a = 0 := by
  rw [read_kernel]
  let i := S.space.presheaf.stalkPushforward CommRingCat f.val.base p
  let l := (stalkFunctor CommRingCat (X:=R.space.toTopCat) (f.val.base p)).map f.val.c
  have b : Bijective i := (ConcreteCategory.isIso_iff_bijective _).mp
    (stalkPushforward.stalkPushforward_iso_of_isInducing _ h.closed.isInducing _ _)
  change l a = 0 ↔ i (l a) = 0
  rw [← map_zero i.hom]
  exact b.1.eq_iff.symm

theorem read_ideal (J : DefiningIdeal R) (x : R.space) (z : LocalRing R x) :
    readStalk J.inclusionMap x z = 0 ↔ z ∈ J.atPoint x := by
  rw [read_kernel]
  change (stalkFunctor CommRingCat (X:=R.space.toTopCat) x).map J.restrictHom z = 0 ↔ _
  rw [RingQuotient.germ_kernel,J.mem_atPoint]
  simp only [J.kernel_eq]

end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
