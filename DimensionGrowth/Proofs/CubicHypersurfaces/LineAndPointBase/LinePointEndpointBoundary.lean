/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointBaseRays
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.SingleZeroEndpoint
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.SingleZeroEndpoint
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldHessianIncidence

/-! Vanishing endpoint strata for the count with a base line and isolated points. Both original endpoint
conditions are retained. Translates of distinct external rays intersect
in at most one point, and the identical-ray case costs f+3 parameters. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.LinePoint
variable {k : Type} [Field k] {f : ℕ}

def retained (O : Set (Vec k 4)) (p : Vec k 4) (S : Set (Vec k (4+2))) : Set (Vec k (4+2)) :=
  {z∈S | front z∈O ∧ front z+p∈O}

def externalRays (M : NormalForms k 4 f) (U : Submodule k (Vec k 4)) : Set (Vec k 4) :=
  ⋃ q : ↥(M.base \ linearPoints U), (q.val.submodule : Set (Vec k 4))

theorem externalRays_dimension [Infinite k] (M : NormalForms k 4 f) (U : Submodule k (Vec k 4))
    (fin : (M.base \ linearPoints U).Finite) : dimAtMost (externalRays M U) 1 := by
  let _ : Fintype ↥(M.base \ linearPoints U) := fin.fintype
  apply finiteUnion_dim
  intro q
  apply dimAtMost_of_affineDim_le
  rw [subspace_affineDim,q.val.finrank_submodule]

private theorem translatedRays (M : NormalForms k 4 f) (U : Submodule k (Vec k 4))
    (fin : (M.base \ linearPoints U).Finite) (p : Vec k 4) (outside : p∉externalRays M U) :
    {x | x∈externalRays M U ∧ x+p∈externalRays M U}.Finite := by
  let T := M.base \ linearPoints U
  let _ : Fintype T := fin.fintype
  let pair (u v : T) := {x : Vec k 4 | x∈u.val.submodule ∧ x+p∈v.val.submodule}
  have small (u v : T) : (pair u v).Subsingleton := by
    intro x hx y hy
    by_cases mem : v.val.rep∈u.val.submodule
    · have le : v.val.submodule≤u.val.submodule := v.val.submodule_eq ▸ (Submodule.span_singleton_le_iff_mem _ _).mpr mem
      have hp : p∈u.val.submodule := by simpa only [add_sub_cancel_left] using u.val.submodule.sub_mem (le hx.2) hx.1
      exact (outside (Set.mem_iUnion.mpr ⟨u,hp⟩)).elim
    have dis : Disjoint u.val.submodule v.val.submodule := v.val.submodule_eq ▸ Submodule.disjoint_span_singleton_of_notMem mem
    have dv : x-y∈v.val.submodule := by simpa only [add_sub_add_right_eq_sub] using v.val.submodule.sub_mem hx.2 hy.2
    have h : x-y∈(u.val.submodule⊓v.val.submodule : Submodule k (Vec k 4)) := ⟨u.val.submodule.sub_mem hx.1 hy.1,dv⟩
    exact sub_eq_zero.mp ((Submodule.mem_bot k).mp (dis.eq_bot ▸ h))
  apply (Set.finite_iUnion fun u : T ↦ Set.finite_iUnion fun v : T ↦ (small u v).finite).subset
  rintro x ⟨left,right⟩
  obtain ⟨u,hu⟩ := Set.mem_iUnion.mp left
  obtain ⟨v,hv⟩ := Set.mem_iUnion.mp right
  exact Set.mem_iUnion.mpr ⟨u,Set.mem_iUnion.mpr ⟨v,hu,hv⟩⟩

/-- For a single zero endpoint, the fixed nonzero output coordinate gives
one nontrivial scalar equation over each surviving radial line. -/
theorem oneZero [Infinite k] (M : NormalForms k 4 f) (U : Submodule k (Vec k 4))
    (fin : (M.base \ linearPoints U).Finite) (O : Set (Vec k 4)) (off : ∀ x∈O,x∉U) (p : Vec k 4) (v : Vec k f) :
    dimAtMost (retained O p (oneZeroEndpointFiber M p v)) 2 := by
  classical
  by_cases zero : v=0
  · subst v
    apply Or.inl (Set.eq_empty_iff_forall_notMem.mpr ?_)
    rintro z ⟨⟨⟨na,eq⟩,h⟩,_⟩
    let a := (back z : Vec k 2)
    have non : a 0≠0 ∧ a 1≠0 := mul_ne_zero_iff.mp (left_ne_zero_of_mul na)
    rcases h with ⟨left,right⟩ | ⟨left,right⟩
    · exact right ((smul_eq_zero.mp (by simpa [left] using eq : a 1 • M.mapValue (front z+p)=0)).resolve_left non.2)
    · exact left ((smul_eq_zero.mp (by simpa [right] using eq : a 0 • M.mapValue (front z)=0)).resolve_left non.1)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp zero
  let T := M.base \ linearPoints U
  let _ : Fintype T := fin.fintype
  let pieces (q : T) := radialEndpointPiece M q.val.rep 0 p 1 i (v i) ∪
    radialEndpointPiece M q.val.rep (-p) (-p) 0 i (v i)
  have small (q) : dimAtMost (pieces q) (2:ℕ) := dimAtMost_union
    (radialEndpointPiece_dimAtMost M _ _ _ _ i hi) (radialEndpointPiece_dimAtMost M _ _ _ _ i hi)
  apply dimAtMost_subset _ (finiteUnion_dim pieces small)
  rintro z ⟨⟨⟨_,eq⟩,branch⟩,xo,yo⟩
  have val := congrFun eq i
  rcases branch with ⟨left,_⟩ | ⟨_,right⟩
  · obtain ⟨q,hq,on⟩ := outsideRay M U (off _ xo) left
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (q.submodule_eq ▸ on)
    exact Set.mem_iUnion.mpr ⟨⟨q,hq⟩,Or.inl ⟨s,by simpa using hs.symm,
      by simpa [hs,left,add_eq_zero_iff_eq_neg] using val⟩⟩
  · obtain ⟨q,hq,on⟩ := outsideRay M U (off _ yo) right
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (q.submodule_eq ▸ on)
    exact Set.mem_iUnion.mpr ⟨⟨q,hq⟩,Or.inr ⟨s,by simp [hs],by simpa [hs,right,add_eq_zero_iff_eq_neg] using val⟩⟩

/-- Two zero endpoints have at most three parameters. Three require
zero frequency and a displacement on a surviving radial line. -/
theorem twoZero [Infinite k] (M : NormalForms k 4 f) (U : Submodule k (Vec k 4))
    (fin : (M.base \ linearPoints U).Finite) (O : Set (Vec k 4)) (off : ∀ x∈O,x∉U)
    (p : Vec k 4) (v : Vec k f) :
    let S := retained O p (twoZeroEndpointsFiber M p v)
    dimAtMost S 3 ∧ (3≤affineDim S → p∈externalRays M U ∧ v=0) := by
  intro S
  let A := {x | x∈externalRays M U ∧ x+p∈externalRays M U}
  have ray (x) (xo : x∈O) (on : M.mapValue x=0) : x∈externalRays M U := by
    obtain ⟨q,hq,mem⟩ := outsideRay M U (off x xo) on
    exact Set.mem_iUnion.mpr ⟨⟨q,hq⟩,mem⟩
  have sub : S⊆parametrizedImage A (X : Fin (4+2) → Poly k (4+2)) := by
    rintro z ⟨hz,xo,yo⟩
    exact ⟨front z,⟨ray _ xo hz.2.1,ray _ yo hz.2.2.1⟩,back z,by simpa only [eval_X] using
      (show Fin.append (front z : Vec k 4) (back z : Vec k 2)=z from Fin.append_castAdd_natAdd)⟩
  have bound := (affineDim_mono sub).trans (parametrizedImage_dimension A _)
  have small : dimAtMost A (1:ℕ) := dimAtMost_subset (fun _ h ↦ h.1) (externalRays_dimension M U fin)
  refine ⟨dimAtMost_of_affineDim_le _ (bound.trans ((add_le_add_left (affineDim_le_of_dimAtMost small) 2).trans (by decide))),?_⟩
  intro high
  constructor
  · by_contra outside
    have low := affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite (translatedRays M U fin p outside))
    exact (by decide : ¬(3:WithBot ℕ∞)≤2) ((high.trans bound).trans ((add_le_add_left low 2).trans (by decide)))
  · rcases S.eq_empty_or_nonempty with empty|⟨z,hz⟩
    · rw [empty,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton] at high
      exact ((by decide : ¬(3:WithBot ℕ∞)≤⊥) high).elim
    · exact hz.1.2.2.2

end DimensionGrowth.LinePoint
