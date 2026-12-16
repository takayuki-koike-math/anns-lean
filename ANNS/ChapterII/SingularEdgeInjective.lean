module

public import ANNS.ChapterII.SingularEdgeSurjective

/-! # ANNS II.3.81. Vanishing of a class is detected by a Čech primitive on a refinement. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge

universe u

open scoped Simplicial
open Integral.CechSimplicial Integral.FirstQuadrant
open Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y Z : TopCat.{u}} {ι κ τ : Type u}
    {U : ι → Opens X} {V : κ → Opens Y} {W : τ → Opens Z}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F] {m n p q : ℕ}

open SmallSingular
open scoped Topology
open Integral.FirstQuadrant.Diagram

theorem on_axis (a : A (GX X G) U m) : OnAxis (axis U G m a) := by
  let v : ((K U G).vertical m 0).ker := ⟨embed U G m a,by
    change (-1 : ℤ)^m • differential (patches U) G 0 m (embed U G m a) = 0
    rw [embed_closed, smul_zero]⟩
  exact ((K U G).single_edge m v).2.1

theorem entry_zero_at_zero (a : A (GX X G) U 0) (ha : d (GX X G) U 0 a = 0)
    (he : entry a ha = 0) : a = 0 := by
  obtain ⟨t,ht⟩ := (Submodule.Quotient.mk_eq_zero _).mp he
  have hz : t.val = 0 := by
    funext i j
    exact t.property i j (by omega)
  have e : (K U G).d t.val = axis U G 0 a := congrArg Subtype.val ht
  apply axis_injective
  rw [← e,hz,map_zero,map_zero]

variable [T2Space X] [ParacompactSpace X] (h : LocallyContractibleSpace X)

include h in
theorem primitive_after_refinement (hu : iSup U = ⊤) (a : A (GX X G) U (m+1))
    (ha : d (GX X G) U (m+1) a = 0) (he : entry a ha = 0) :
    ∃ (κ : Type u) (V : κ → Opens X) (_ : iSup V = ⊤) (r : Refinement U V)
      (b : A (GX X G) V m), d (GX X G) V m b = pull (GX X G).obj r (m+1) a := by
  have : LocallyPathConnectedSpace X := locally_path_connected h
  obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp he
  have hd : (K U G).d x.val = axis U G (m+1) a := congrArg Subtype.val hx
  have hdeg : x.val ∈ (K U G).total.space m := by
    intro i j hij
    exact x.property i j (by omega)
  obtain ⟨κ,V,hv,r,t,ht,hb⟩ := normalize h hu x.val hdeg (by rw [hd]; exact on_axis a)
  let y := (rho r G).ambient x.val - (K V G).d t
  have hy : y ∈ (K V G).total.space m :=
    Submodule.sub_mem _ ((rho r G).ambient_total _ _ hdeg) (lower_diagonal ht)
  have hdy : (K V G).d y = axis V G (m+1) (pull (GX X G).obj r (m+1) a) := by
    unfold y
    rw [map_sub,(K V G).d_square,sub_zero,(rho r G).ambient_d,hd]
    exact (refinement r).axis_sections a
  obtain ⟨b,e⟩ := axis_lift y hy hb (by rw [hdy]; exact on_axis _)
  refine ⟨κ,V,hv,r,b,axis_injective ?_⟩
  rw [← axis_d,e,hdy]

include h in
theorem leg_zero (hu : iSup U = ⊤) (z : Hc (GX X G) U m)
    (he : toSingular hu G m z = 0) : leg (GX X G).obj m hu z = 0 := by
  obtain ⟨a,ha,rfl⟩ := cl_surj z
  have hz : entry a ha = 0 := by
    rw [← fromCover_cl hu, ← toTotal_toSingular,he,map_zero]
  cases m with
  | zero =>
    have e := entry_zero_at_zero a ha hz
    have h₀ : cl a ha = 0 := by
      have hh := cl_sub a a ha ha
      rw [sub_self (cl _ _)] at hh
      exact (cl_eq_mk _ _ _ _ (by rw [e,sub_zero])).trans hh
    rw [h₀,map_zero]
  | succ m =>
    obtain ⟨κ,V,hv,r,b,hb⟩ := primitive_after_refinement h hu a ha hz
    rw [← leg_apply _ _ _ hv r,cl_pull]
    exact (congrArg (leg (GX X G).obj (m+1) hv) ((cl_zero_iff _ _).mpr ⟨b,hb⟩)).trans
      (map_zero _)

include h in
theorem comparison_injective (G : Type u) [AddCommGroup G] (m : ℕ) :
    Function.Injective (comparison X G m) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨D,x,rfl⟩ := global_rep _ _ z
  rw [comparison_leg] at hz
  exact leg_zero h D.total x hz

def locallyContractible (G : Type u) [AddCommGroup G] (m : ℕ) :
    Global (GX X G) m ≃+ AlgebraicTopology.SingularCohomology X G m :=
  AddEquiv.ofBijective (comparison X G m)
    ⟨comparison_injective h G m,comparison_surjective h G m⟩

end ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
