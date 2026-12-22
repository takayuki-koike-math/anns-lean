module

public import ANNSUedaBridge.FormalTensorRestrict
public import ANNSUedaBridge.FormalModuleUnit

/-! # ANNS IV.2.19. Simultaneous analytic representatives and formal sections on ambient opens -/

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

open ModuleTower
namespace FormalSpace.Completed
open JetStage

variable {M N P : Sh R} {L : Type}

namespace Division
open Oka.Grauert Oka.Stein
variable {I K T : Type} [Fintype I] [Fintype K] [Fintype T]

theorem frame_at (hj : J.IsCoherent) (x : R.space) :
    ∃ B : Opens R.space, x ∈ B ∧ Framed J B := J.finite_iff.mp hj.1 x

theorem tuple_at (b : x ∈ B) (z : I → At M x) :
    ∃ (A : Opens R.space) (a : x ∈ A) (_ : A ≤ B) (s : I → Coherence.Sec M A),
      vals a s = z := by
  choose D _ d t w using fun i => atGerm_exists M b (z i)
  let A : Opens R.space := ⟨(B : Set R.space) ∩ ⋂ i, (D i : Set R.space),
    B.isOpen.inter (isOpen_iInter_of_finite fun i => (D i).isOpen)⟩
  have a : x ∈ A := ⟨b,Set.mem_iInter.mpr d⟩
  have j (i : I) : A ≤ D i := fun _ h => Set.mem_iInter.mp h.2 i
  exact ⟨A,a,fun _ h => h.1,fun i => Coherence.cut M (j i) (t i),
    funext fun i => (atGerm_cut (j i) a (t i)).trans (w i)⟩

theorem scalar_tuple_at (b : x ∈ B) (z : I → LocalRing R x) :
    ∃ (A : Opens R.space) (a : x ∈ A) (_ : A ≤ B) (s : I → Fun R A),
      coord a s = z := by
  obtain ⟨A,i,a,s,u⟩ := coefficient_representatives (R := ComplexGeometry.structureSheaf R)
    b (fun i => forgetStalk R x (z i))
  exact ⟨A,a,i,s,funext fun j => (forgetStalk R x).injective
    ((forgetStalk_germ a (s j)).trans (u j))⟩

theorem formal_inside (b : p.val ∈ B) {W : Opens J.base} (v : p ∈ W) :
    ∃ (A : Opens R.space), p.val ∈ A ∧ A ≤ B ∧ J.pre A ≤ W := by
  obtain ⟨D,rfl⟩ := J.pre_surjective W
  exact ⟨B ⊓ D,⟨b,v⟩,inf_le_left,fun _ q => q.2⟩

abbrev secGerm (J : DefiningIdeal R) (M : Sh R) (p : J.base) (b : p.val ∈ B) :
    Vectors J M (J.pre B) →+ At (sheaf J M) p :=
  atGerm (R:=object J) (sheaf J M) (B:=J.pre B) (x:=p) b

abbrev scalarGerm (J : DefiningIdeal R) (p : J.base) (b : p.val ∈ B) :
    Model.Sec J (J.pre B) →+* LocalRing (object J) p :=
  germAt (object J) (x:=p) (U:=J.pre B) b

theorem vector_at (b : p.val ∈ B) (z : At (sheaf J M) p) :
    ∃ (A : Opens R.space) (a : p.val ∈ A) (_ : A ≤ B) (s : Vectors J M (J.pre A)),
      secGerm J M p a s = z := by
  obtain ⟨W,_,v,s,rfl⟩ := atGerm_exists (R:=object J) (sheaf J M) (B:=J.pre B) (x:=p) b z
  obtain ⟨D,u,j,i⟩ := formal_inside b v
  exact ⟨D,u,j,Coherence.cut (sheaf J M) i s,atGerm_cut (R:=object J) (M:=sheaf J M)
    (x:=p) i u s⟩


end Division

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
