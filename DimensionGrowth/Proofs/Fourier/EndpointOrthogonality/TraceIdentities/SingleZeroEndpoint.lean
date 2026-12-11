/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.ZeroEndpointIntersections
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus

/-! On a single vanishing endpoint the other nonzero output fixes one
scalar. A finite projective base confines the vanishing endpoint to finitely
many radial lines. The resulting three parameters satisfy a proper equation. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {t f : ℕ}

def fullEndpointFiber (M : NormalForms k t f) (p : Vec k t) (v : Vec k f) : Set (Vec k (t+2)) :=
  {z | let a : Vec k 2 := back z
       a 0*a 1*(a 0+a 1) ≠ 0 ∧ a 0 • M.mapValue (front z) + a 1 • M.mapValue (front z+p) = -v}

def oneZeroEndpointFiber (M : NormalForms k t f) (p : Vec k t) (v : Vec k f) : Set (Vec k (t+2)) :=
  {z ∈ fullEndpointFiber M p v |
    (M.mapValue (front z) = 0 ∧ M.mapValue (front z+p) ≠ 0) ∨
    (M.mapValue (front z) ≠ 0 ∧ M.mapValue (front z+p) = 0)}

theorem fullEndpointFiber_partition (M : NormalForms k t f) (p : Vec k t) (v : Vec k f) :
    fullEndpointFiber M p v = (twoEndpointFiber M p v ∪ oneZeroEndpointFiber M p v) ∪ twoZeroEndpointsFiber M p v := by
  ext z
  constructor
  · intro hz
    by_cases left : M.mapValue (front z) = 0
    · by_cases right : M.mapValue (front z+p) = 0
      · exact Or.inr ⟨hz.1,left,right,by simpa [left,right] using hz.2.symm⟩
      · exact Or.inl (Or.inr ⟨hz,Or.inl ⟨left,right⟩⟩)
    · by_cases right : M.mapValue (front z+p) = 0
      · exact Or.inl (Or.inr ⟨hz,Or.inr ⟨left,right⟩⟩)
      · exact Or.inl (Or.inl ⟨hz.1,left,right,hz.2⟩)
  · rintro ((both | one) | zero)
    · exact ⟨both.1,both.2.2.2⟩
    · exact one.1
    · exact ⟨zero.1,by simp [zero.2.1,zero.2.2.1,zero.2.2.2]⟩

private def radialEndpointPiece (M : NormalForms k t f) (w d e : Vec k t) (c : Fin 2) (i : Fin f)
    (v : k) : Set (Vec k (t+2)) := {z | ∃ s : k,
      front z = s • w + d ∧ back z c * M.mapValue (s • w + e) i + v = 0}

private theorem radialEndpointPiece_dimAtMost [Infinite k] (M : NormalForms k t f) (w d e : Vec k t)
    (c : Fin 2) (i : Fin f) {v : k} (nv : v ≠ 0) : dimAtMost (radialEndpointPiece M w d e c i v) 2 := by
  let Xs (h : Fin t) : Poly k 3 := X 0 * C (w h) + C (e h)
  let P : Poly k 3 := X c.succ * aeval Xs (M.outputs i) + C v
  have nz : P ≠ 0 := by
    intro zero
    apply nv
    have van : eval (0 : Vec k 3) P = 0 := by rw [zero,map_zero]
    simpa only [P,map_add,map_mul,eval_X,Pi.zero_apply,zero_mul,eval_C,zero_add] using van
  let G : Fin (t+2) → Poly k (3+0) := Fin.append
    (fun h ↦ X ((0:Fin 3).castAdd 0) * C (w h) + C (d h)) (fun j : Fin 2 ↦ X (j.succ.castAdd 0))
  let S := {u | eval u P = 0}
  have dim : dimAtMost S (2:ℕ) := hypersurface_dimAtMost nz
  have sub : radialEndpointPiece M w d e c i v ⊆ parametrizedImage S G := by
    rintro z ⟨s,hx,hv⟩
    let u : Vec k 3 := Fin.cons s (back z : Vec k 2)
    have val : eval u (aeval Xs (M.outputs i)) = M.mapValue (s • w + e) i := by
      change aeval (R := k) u (aeval Xs _) = _
      rw [comp_aeval_apply,aeval_eq_eval]
      exact congrArg (fun q ↦ eval q (M.outputs i)) (funext fun j ↦ by simp [Xs,u])
    have on : u ∈ S := by
      change eval u P = 0
      simpa only [P,map_add,map_mul,eval_X,val,u,Fin.cons_succ,eval_C] using hv
    refine ⟨u,on,Fin.elim0,?_⟩
    funext j
    cases j using Fin.addCases with
    | left h => simpa [G,u,Pi.smul_apply,front] using (congrFun hx h).symm
    | right j => simp [G,u,back]
  exact dimAtMost_of_affineDim_le _ ((affineDim_mono sub).trans ((parametrizedImage_dimension S G).trans
    (by simpa only [Nat.cast_zero,add_zero] using affineDim_le_of_dimAtMost dim)))

/-- For every finite projective base the piece with exactly one zero
endpoint has dimension at most two, on both sides of the displacement. -/
theorem finiteBase_oneZeroEndpoint [Infinite k] (M : NormalForms k t f) (finite : M.base.Finite)
    (p : Vec k t) (v : Vec k f) : dimAtMost (oneZeroEndpointFiber M p v) 2 := by
  classical
  by_cases zero : v = 0
  · subst v
    apply Or.inl
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro z ⟨⟨na,eq⟩,h⟩
    let a := (back z : Vec k 2)
    have non : a 0 ≠ 0 ∧ a 1 ≠ 0 := mul_ne_zero_iff.mp (left_ne_zero_of_mul na)
    rcases h with ⟨left,right⟩ | ⟨left,right⟩
    · exact right ((smul_eq_zero.mp (by simpa [left] using eq : a 1 • M.mapValue (front z+p) = 0)).resolve_left non.2)
    · exact left ((smul_eq_zero.mp (by simpa [right] using eq : a 0 • M.mapValue (front z) = 0)).resolve_left non.1)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp zero
  obtain ⟨R,cover⟩ := normalForms_finiteBase_directions M finite
  let index := (Fintype.equivFin R).symm
  let pieces (j : Fin (Fintype.card R)) := radialEndpointPiece M (index j) 0 p 1 i (v i) ∪
    radialEndpointPiece M (index j) (-p) (-p) 0 i (v i)
  have small (j) : dimAtMost (pieces j) (2:ℕ) := dimAtMost_union
    (radialEndpointPiece_dimAtMost M _ _ _ _ i hi) (radialEndpointPiece_dimAtMost M _ _ _ _ i hi)
  apply dimAtMost_subset _ (dimAtMost_iUnion_fin pieces small)
  rintro z ⟨⟨_,eq⟩,branch⟩
  have val := congrFun eq i
  rcases branch with ⟨left,_⟩ | ⟨_,right⟩
  · obtain ⟨w,hw,on⟩ := (cover _).mp left
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp on
    let j := index.symm ⟨w,hw⟩
    refine Set.mem_iUnion.mpr ⟨j,Or.inl ⟨s,?_,?_⟩⟩
    · simpa [j] using hs.symm
    · simpa [j,hs,left,add_eq_zero_iff_eq_neg] using val
  · obtain ⟨w,hw,on⟩ := (cover _).mp right
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp on
    let j := index.symm ⟨w,hw⟩
    refine Set.mem_iUnion.mpr ⟨j,Or.inr ⟨s,?_,?_⟩⟩
    · simp [j,hs]
    · simpa [j,hs,right,add_eq_zero_iff_eq_neg] using val

end DimensionGrowth
