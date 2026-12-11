/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollOrdinaryChart
import all DimensionGrowth.Statements.Local
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryOutputLine
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.NonzeroCentreLevels
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane

/-! A proper linear cut on the original output pencil costs one scalar
dimension. Removing the cut preserves every three-dimensional component of
an arbitrary retained endpoint set. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineCubicScroll
variable {k : Type} [Field k] [IsAlgClosed k] {M : NormalForms k 4 4}

private theorem scalarCut (p v : Vec k 4) (ind : v∉k ∙ M.mapValue p)
    (levels : ∀ w≠0,affineDim (M.fiber w)≤1) (f : Dual k (Vec k 4))
    (live : f v≠0 ∨ f (M.mapValue p)≠0) :
    dimAtMost {z∈twoEndpointFiber M p v | f (centreOutput v (M.mapValue p) (back z))=0} 2 := by
  let Q := aeval (R:=k) (centreOutputPolys v (M.mapValue p)) (functionalPolynomial f)
  have ev (a : Vec k 2) : eval a Q=f (centreOutput v (M.mapValue p) a) := by
    change aeval (R:=k) a (aeval _ _)=_
    rw [comp_aeval_apply,aeval_eq_eval,eval_functionalPolynomial]
    exact congrArg f (funext fun i ↦ centreOutput_eval _ _ i _)
  have nz : Q≠0 := by
    intro zero
    have vanish (s a : k) : f (s • v+a • M.mapValue p)=0 := by
      obtain ⟨b,r,sum,prod⟩ := prescribedCentreScalars s a
      have eq : centreOutput v (M.mapValue p) ![b,r]=s • v+a • M.mapValue p := by
        simp only [centreOutput,Matrix.cons_val_zero,Matrix.cons_val_one,neg_add_rev,←neg_smul,sum,prod,add_comm]
      rw [←eq,←ev,zero,map_zero]
    exact live.elim (fun h ↦ h (by simpa using vanish 1 0)) (fun h ↦ h (by simpa using vanish 0 1))
  let A : Chart k 2 := ⟨[Q],[]⟩
  let X (j : Fin 4) := ((centreLevelChart M p v j).meet (A.pullCoordinates (Fin.natAdd 4))).carrier
  have base : dimAtMost A.carrier (1:ℕ) := by simpa [A,Chart.carrier] using hypersurface_dimAtMost (d:=1) nz
  apply dimAtMost_subset _ (dimAtMost_iUnion_fin X (fun j ↦ endpointCentre_cut_dimension (d:=1) (e:=1)
    M p v j A base (fun a _ na ↦ dimAtMost_of_affineDim_le _ (levels _ (fun eq ↦ na (congrFun eq j))))))
  rintro z ⟨hz,cut⟩
  have src : z∈nonzeroCentreEndpointFiber M p v := by
    rcases (twoEndpointFiber_splitCentre M p v ▸ hz : z∈nonzeroCentreEndpointFiber M p v ∪ zeroCentreEndpointFiber M p v) with yes|bad
    · exact yes
    exact (ind (Submodule.mem_span_singleton.mpr ⟨_,(zeroCentre_proportional M p v bad).symm⟩)).elim
  obtain ⟨j,hj⟩ := nonzeroCentre_mem_chart M p v src
  have ha : back (m:=4) z∈A.carrier := by simpa [A,Chart.carrier,ev] using cut
  exact Set.mem_iUnion.mpr ⟨j,(Chart.meet_mem ..).mpr ⟨hj,(A.pullCoordinates_mem ..).mpr ha⟩⟩

/-- Any other output plane that misses at least one of the two pencil
generators meets the original scalar incidence in dimension at most two. -/
theorem Frame.otherPlane_dimension (D : Frame M) (p v : Vec k 4) (ind : v∉k ∙ M.mapValue p)
    (W : Submodule k (Vec k 4)) (different : v∉W ∨ M.mapValue p∉W) :
    dimAtMost {z∈twoEndpointFiber M p v |
      M.mapValue ((back z 0+back z 1) • front z+back z 1 • p)∈W} 2 := by
  classical
  have sep {x : Vec k 4} (nx : x∉W) : ∃ f : Dual k (Vec k 4),f x≠0 ∧ W≤f.ker := by
    obtain ⟨f,ne,ann⟩ := Submodule.exists_dual_map_eq_bot_of_notMem nx inferInstance
    exact ⟨f,ne,fun y hy ↦ by
      have mem : f y∈W.map f := ⟨y,hy,rfl⟩
      rwa [ann,Submodule.mem_bot] at mem⟩
  have pick : ∃ f : Dual k (Vec k 4),(f v≠0 ∨ f (M.mapValue p)≠0) ∧ W≤f.ker := by
    rcases different with h|h
    · obtain ⟨f,n,l⟩ := sep h;exact ⟨f,Or.inl n,l⟩
    · obtain ⟨f,n,l⟩ := sep h;exact ⟨f,Or.inr n,l⟩
  obtain ⟨f,live,ann⟩ := pick
  apply dimAtMost_subset _ (scalarCut p v ind D.nonzeroLevel_dimension f live)
  rintro z ⟨hz,mem⟩
  have eq : M.mapValue ((back z 0+back z 1) • front z+back z 1 • p)=centreOutput v (M.mapValue p) (back z) := twoEndpoint_clearedCentre M p v hz
  exact ⟨hz,by rw [←eq];exact ann mem⟩

omit [IsAlgClosed k] in
/-- A component of dimension three survives an arbitrary deletion of
dimension at most two, with no constructibility requirement on the mask. -/
theorem topComponent_diff_small {n : ℕ} {S C Z : Set (Vec k n)} (top : topComponent S C 3)
    (low : dimAtMost Z 2) : topComponent (S \ Z) C 3 := by
  have cover : vanishingIdeal k (S \ Z) ⊓ vanishingIdeal k Z≤vanishingIdeal k C := by
    intro f hf x hx
    apply top.2.2.2 hx f
    intro y hy
    by_cases on : y∈Z
    · exact hf.2 y on
    exact hf.1 y ⟨hy,on⟩
  refine ⟨top.1,top.2.1,top.2.2.1,?_⟩
  rcases top.2.1.inf_le.mp cover with small|bad
  · exact fun x hx f hf ↦ small hf x hx
  have sub : C⊆zeroLocus k (vanishingIdeal k Z) := fun x hx f hf ↦ bad hf x hx
  have cap := affineDim_mono sub
  rw [top.2.2.1,show affineDim (zeroLocus k (vanishingIdeal k Z))=affineDim Z by
    rw [affineDim,(vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le Z)).antisymm (le_vanishingIdeal_zeroLocus _)];rfl] at cap
  exact (by decide : ¬(3 : WithBot ℕ∞)≤2) (cap.trans (affineDim_le_of_dimAtMost low)) |>.elim

end DimensionGrowth.SingleLineCubicScroll
