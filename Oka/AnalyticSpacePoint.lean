module

public import Oka.AnalyticSpaceImmersionStable
public import Oka.PointBase
public import Oka.GlobalConstants

/-! The reduced complex point and its closed embeddings. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}

abbrev pt : AnalyticSpace := ofReduced Serre.point_atlas
abbrev star : pt := (⟨0,trivial⟩ : Serre.Pt)

instance pt_single : Subsingleton (pt : Type) := inferInstanceAs (Subsingleton Serre.Pt)
instance pt_nonempty : Nonempty (pt : Type) := ⟨star⟩

def pointIn (x : X) : pt ⟶ X :=
  fromReduced Serre.point_atlas (AnalyticGerm.constMap Serre.point_atlas X.A x)

theorem point_unique (f : pt ⟶ X) : f = pointIn (X := X) (f.base star) :=
  reduced_ext fun t => congrArg f.base (Subsingleton.elim t star)

theorem global_onto [Subsingleton X] (x : X) : Function.Surjective (global X.R x) := by
  intro s
  obtain ⟨V,_,h,t,rfl⟩ := StalkRing.repr s (show x ∈ (⊤ : Opens X) from trivial)
  have e : V = ⊤ := top_unique (fun y _ => Subsingleton.elim x y ▸ h)
  subst V
  exact ⟨t,rfl⟩

theorem pt_scalar (p : pt) : Function.Surjective (pt.scalarAt p) :=
  (global_onto p).comp (pt.atlas.scalars_onto)

theorem pt_scalar_residue (p : pt) (s : pt.LocalRing p) : pt.scalarAt p (pt.residue p s) = s := by
  obtain ⟨z,rfl⟩ := pt_scalar p s
  rw [residue_scalar]

theorem pt_closed (f : pt ⟶ X) : ClosedImmersion f where
  closed := ⟨Topology.IsEmbedding.of_subsingleton _,by
    have e : Set.range f.base = {f.base star} :=
      Set.ext fun x => ⟨fun ⟨y,h⟩ => h ▸ congrArg f.base (Subsingleton.elim y star),
        fun h => ⟨star,Eq.symm h⟩⟩
    rw [e]
    exact isClosed_singleton⟩
  onto t s := ⟨_,(f.scalar t _).trans (pt_scalar_residue t s)⟩

theorem pt_kernel (f : pt ⟶ X) (t : pt) :
    RingHom.ker (f.stalkMap t) = maximal X.T (f.base t) := by
  ext s
  rw [RingHom.mem_ker,mem_maximal,← f.residue]
  exact ⟨fun h => by rw [h,map_zero],fun h => by
    rw [← pt_scalar_residue t (f.stalkMap t s),show pt.residue t _ = 0 from h,map_zero]⟩

abbrev pointIdeal (x : X) : X.ClosedIdeal := (pt_closed (pointIn x)).defining

theorem pointIdeal_here (x : X) : (pointIdeal x).ideal x = maximal X.T x :=
  ((pt_closed (pointIn x)).defining_kernel star).trans (pt_kernel (pointIn x) star)
end Oka.Grauert.AnalyticSpace
