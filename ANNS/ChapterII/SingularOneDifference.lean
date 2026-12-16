module

public import ANNS.ChapterII.SingularOneLocal

/-! # ANNS II.3.81, II.3.85. Construct the locally constant Čech cocycle from chartwise path primitives. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Simplicial

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne

open Comparison ANNS.Integral ANNS.SmallSingular
open ANNS.Integral.SmallSingular

universe u

variable {X : TopCat.{u}} {ι : Type u} {U : ι → Opens X}
    {G : Type u} [AddCommGroup G]

open ANNS.AlgebraicTopology unitInterval

attribute [local instance] OrderedCech.has_ext


variable [LocallyPathConnectedSpace X]
variable (c : SingularCycles X G) (v : ι → X → G)
    (h : ∀ i, ∀ {x y : X} (p : Path x y), Set.range p ⊆ U i →
      c.val (pathSimplex p) = v i x - v i y)

include h in
theorem difference_local (t : Fin 2 → ι) :
    IsLocallyConstant (fun x : meet U t ↦ v (t 1) x.val - v (t 0) x.val) := by
  apply local_on_paths (meet U t) (fun y ↦ v (t 1) y - v (t 0) y)
  intro x y p hp
  have e := (h (t 1) p (fun _ hz ↦ hp hz 1)).symm.trans
    (h (t 0) p (fun _ hz ↦ hp hz 0))
  change v (t 1) x - v (t 0) x = v (t 1) y - v (t 0) y
  calc
    _ = (v (t 1) x - v (t 1) y) + v (t 1) y - v (t 0) x := by abel
    _ = _ := by rw [e]; abel

def difference : A (GX X G) U 1 :=
  fun t ↦ ⟨fun x ↦ v (t 1) x.val - v (t 0) x.val,difference_local c v h t⟩

theorem difference_entry (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
    v j x - v i x = entry (difference c v h) i j x :=
  (entry_eq (difference c v h) ![i,j]
    ⟨x,by intro k; fin_cases k; exact hi; exact hj⟩).symm

theorem difference_closed : d (GX X G) U 1 (difference c v h) = 0 := by
  funext t
  obtain ⟨i,j,k,rfl⟩ : ∃ i j k, t = ![i,j,k] :=
    ⟨t 0,t 1,t 2,by funext l; fin_cases l <;> rfl⟩
  let W := meet U ![i,j,k]
  have f : W ≤ U i := fun _ hx ↦ hx 0
  have g : W ≤ U j := fun _ hx ↦ hx 1
  have l : W ≤ U k := fun _ hx ↦ hx 2
  apply Subtype.ext
  funext x
  refine (congrArg (eval G x)
    (OrderedCech.delta_one (GX X G).obj U (difference c v h) i j k f g l)).trans ?_
  change (v k x.val - v j x.val) - (v k x.val - v i x.val) + (v j x.val - v i x.val) = 0
  abel

theorem difference_class (hu : iSup U = ⊤) :
    SingularEdge.toSingular hu G 1 (cl (difference c v h) (difference_closed c v h)) =
      singularClass c := by
  apply loopValue_ext
  intro x γ
  obtain ⟨i,hi⟩ := covers hu x
  obtain ⟨n,t,j,_,h₀,h₁,ht,hj,hj',hs,hs'⟩ :=
    ANNS.PathSubdivision.loop_subdivision (sets U) (fun k ↦ (U k).isOpen) (covers hu) i hi γ
  have H (k) (hk : k ≤ n) : Set.MapsTo γ (Set.Icc (t k) (t (k+1))) (U (j k)) := by
    rcases hk.eq_or_lt with rfl | hl
    · exact hs'
    · exact fun z hz ↦ hs k hl ⟨hz.1,hz.2.trans (ht (k+1) hl).le⟩
  have ht' := fun k hk ↦ (ht k hk).le
  have E := telescope γ c _ t j v (difference_entry c v h) h n ht' H
  rw [h₀,h₁,Path.subpath_zero_one,
    show pathSimplex (γ.cast γ.source γ.target) = pathSimplex γ from rfl,
    γ.source,γ.target,hj,hj',sub_self,zero_add] at E
  obtain ⟨a,ha⟩ := representative
    (SingularEdge.toSingular hu G 1 (cl (difference c v h) (difference_closed c v h)))
  rw [← ha,loopValue_class,loopValue_class,E]
  exact path_sum _ a t j hu _ ha.symm γ n h₀ h₁ (hj.trans hj'.symm) ht' H

end ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne
