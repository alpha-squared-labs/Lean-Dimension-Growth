/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzAffinePhaseDimension
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.AllGeometricPencilSections
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.BoundaryProjection
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import TauCeti.Algebra.MvPolynomial.PDeriv
import Mathlib.Logic.Equiv.Fin.Rotate

/-! The proper pencil of the original inhomogeneous equations in KATZ.
The fixed hyperplane is the last coordinate in the specialization matrices. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Katz

variable {k : Type} [Field k] {n r : ℕ}

/-- Homogenization of an affine equation with the last coordinate as denominator. -/
def affinePencilForm (g : Poly k n) (d : ℕ) : Poly k (n+1) :=
  rename (finRotate (n+1)).symm (homogenized g d)

theorem affinePencilForm_homogeneous (g : Poly k n) (d : ℕ) : (affinePencilForm g d).IsHomogeneous d :=
  IsHomogeneous.rename_isHomogeneous (homogenized_homogeneous ..)

private theorem eval_last (g : Poly k n) (d : ℕ) (x : Vec k n) (c : k) :
    eval (Fin.snoc x c) (affinePencilForm g d) = eval (Fin.cons c x) (homogenized g d) := by
  rw [affinePencilForm,eval_rename]
  apply congrArg (fun y ↦ eval y (homogenized g d))
  funext i
  simp only [Function.comp_apply,Fin.snoc_eq_cons_rotate,Equiv.apply_symm_apply]

private theorem geometric_form (g : Poly k n) (d : ℕ) :
    geometric (affinePencilForm g d) = affinePencilForm (geometric g) d := by
  simp only [affinePencilForm,geometric,map_rename,homogenized_map]

/-- The sum for the original affine equations equals the character-weighted counts
of the projective pencil obtained by homogenizing these very equations. -/
theorem affinePhase_eq_homogenizedFibre_sum [Fintype k] (q f : Poly k n) (v : Vec k n)
    (ψ : AddChar k ℂ) (dq : q.totalDegree ≤ 2) (df : f.totalDegree ≤ 3) (nt : ψ ≠ 1) :
    phaseSum ψ {x | eval x q = 0 ∧ eval x f = 0} (dot v) =
      ∑ t : k, ψ t * ((PencilSections.properFibre (affinePencilForm q 2) (affinePencilForm f 3) v t).ncard : ℂ) := by
  simpa only [eval_last,homogenized_atOne q dq,homogenized_atOne f df] using
    PencilSections.phaseSum_eq_properFibre_sum (affinePencilForm q 2) (affinePencilForm f 3) v ψ
      (affinePencilForm_homogeneous ..) (affinePencilForm_homogeneous ..) nt

private theorem dim_reindex (e : Equiv.Perm (Fin n)) (S : Set (Vec k n)) :
    affineDim ((fun x : Vec k n ↦ x ∘ e) ⁻¹' S) = affineDim S := by
  let L := LinearMap.funLeft k k e
  let J := LinearMap.funLeft k k e.symm
  have jl (x : Vec k n) : J (L x) = x := funext fun i ↦ congrArg x (e.apply_symm_apply i)
  have lj (x : Vec k n) : L (J x) = x := funext fun i ↦ congrArg x (e.symm_apply_apply i)
  exact le_antisymm (linearImage_dimension_le _ _ L J (fun _ h ↦ h) (fun x _ ↦ jl x))
    (linearImage_dimension_le _ _ J L (fun x h ↦ show L (J x) ∈ S by rwa [lj]) (fun x _ ↦ lj x))

private theorem locus_rename (e : Equiv.Perm (Fin n)) (gs : Fin r → Poly k n) :
    Marmon.locus (fun i ↦ rename e (gs i)) = (fun x : Vec k n ↦ x ∘ e) ⁻¹' Marmon.locus gs := by
  ext x
  simp only [Marmon.locus,Set.mem_ofPred_eq,Set.mem_preimage,eval_rename]

private theorem defect_rename (e : Equiv.Perm (Fin n)) (gs : Fin r → Poly k n) :
    singularCI (fun i ↦ rename e (gs i)) = (fun x : Vec k n ↦ x ∘ e) ⁻¹' singularCI gs := by
  ext x
  have jac : (jacobian (fun i ↦ rename e (gs i)) x).submatrix id e = jacobian gs (x ∘ e) := by
    ext i j
    change eval x (pderiv (e j) (rename e (gs i))) = eval (x ∘ e) (pderiv j (gs i))
    rw [pderiv_rename e.injective,eval_rename]
  have rank := Matrix.rank_submatrix (jacobian (fun i ↦ rename e (gs i)) x) (Equiv.refl _) e
  change ((jacobian (fun i ↦ rename e (gs i)) x).submatrix id e).rank = _ at rank
  rw [jac] at rank
  simp only [singularCI,Set.mem_preimage,Set.mem_ofPred_eq,eval_rename,rank]

private theorem lastClosure_dim [IsAlgClosed k] (gs : Fin r → Poly k n)
    (hr : r < n) (pos : ∀ i, 1 ≤ (gs i).totalDegree)
    (hd : affineDim (Marmon.locus (Marmon.leadingForms gs)) = ↑(n-r)) :
    affineDim (Marmon.locus (fun i ↦ affinePencilForm (gs i) (gs i).totalDegree)) = ↑(n+1-r) := by
  change affineDim (Marmon.locus (fun i ↦ rename _ (Marmon.closureForms gs i))) = _
  rw [locus_rename,dim_reindex,Marmon.closure_expected_dimension gs hr pos hd]

private theorem lastClosure_defect [IsAlgClosed k] (gs : Fin r → Poly k n) (d : ℕ)
    (pos : ∀ i, 1 ≤ (gs i).totalDegree) (hd : dimAtMost (singularCI (Marmon.leadingForms gs)) d) :
    dimAtMost (singularCI (fun i ↦ affinePencilForm (gs i) (gs i).totalDegree)) (d+1 : ℕ) := by
  apply dimAtMost_of_affineDim_le
  change affineDim (singularCI (fun i ↦ rename _ (Marmon.closureForms gs i))) ≤ _
  rw [defect_rename,dim_reindex]
  exact affineDim_le_of_dimAtMost (Marmon.closure_singular_dimension gs pos hd)


private theorem linearMember (P : Poly k n) (lin : P.IsHomogeneous 1) (t : k) :
    affinePencilForm (P-C t) 1 = rename (Fin.castAdd 1) P - C t * X (Fin.last n) := by
  have h₀ : homogeneousComponent 0 (P-C t) = -C t := by
    simp [map_sub,homogeneousComponent_of_mem lin,homogeneousComponent_of_mem (isHomogeneous_C (Fin n) t)]
  have h₁ : homogeneousComponent 1 (P-C t) = P := by
    simp [map_sub,homogeneousComponent_of_mem lin,homogeneousComponent_of_mem (isHomogeneous_C (Fin n) t)]
  let e := finRotate (n+1)
  have ez : e.symm 0 = Fin.last n := e.symm_apply_eq.mpr finRotate_last.symm
  have es : (e.symm : Fin (n+1) → Fin (n+1)) ∘ Fin.succ = Fin.castAdd 1 := by
    funext i
    exact e.symm_apply_eq.mpr (finRotate_of_lt i.isLt).symm
  change rename e.symm (homogenized (P-C t) 1) = _
  simp only [homogenized,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,h₀,h₁]
  simp [rename_rename,ez,es]
  ring

private theorem linearMember_degree (P : Poly k n) (lin : P.IsHomogeneous 1) (nz : P ≠ 0) (t : k) :
    (P-C t).totalDegree = 1 := by
  rw [sub_eq_add_neg,← map_neg,totalDegree_add_eq_left_of_totalDegree_lt,lin.totalDegree nz]
  simp [lin.totalDegree nz]

private theorem geometric_degree (g : Poly k n) : (geometric g).totalDegree = g.totalDegree := by
  simp only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective]

private theorem geometric_top (g : Poly k n) :
    homogeneousComponent (geometric g).totalDegree (geometric g) = atInfinity g := by
  rw [geometric_degree]
  exact (boundary_map_homogeneousComponent ..).symm

/-- For every algebraic parameter the cone over the actual proper member has
dimension n-2. Its singular cone has dimension at most one more than the
bound on the fixed singular cone at infinity, uniformly in all lower terms. -/
theorem affinePencil_memberGeometry (width : 3 < n) (q f : Poly k n) (v : Vec k n)
    (dq : q.totalDegree = 2) (df : f.totalDegree = 3) (nv : v ≠ 0) (b : ℕ)
    (pair : affineDim {x | eval x (atInfinity f) = 0 ∧ eval x (atInfinity q) = 0} = ↑(n-2))
    (cut : affineDim (homogeneousSection (atInfinity q) (atInfinity f) (geometric (linForm v))) = ↑(n-3))
    (bad : dimAtMost (singularCI ![atInfinity q,atInfinity f,geometric (linForm v)]) b) :
    let Q := geometric (affinePencilForm q 2)
    let F := geometric (affinePencilForm f 3)
    affineDim {x | eval x Q = 0 ∧ eval x F = 0} = ↑(n-1) ∧
    ∀ t : Alg k, let L := rename (Fin.castAdd 1) (geometric (linForm v)) - C t * X (Fin.last n)
                 affineDim (homogeneousSection Q F L) = ↑(n-2) ∧ dimAtMost (singularCI ![Q,F,L]) (b+1 : ℕ) := by
  let P := geometric (linForm v)
  have lin : P.IsHomogeneous 1 := (show (linForm v).IsHomogeneous 1 from
    IsHomogeneous.sum _ _ 1 fun i _ ↦ isHomogeneous_C_mul_X (v i) i).map _
  have nz : P ≠ 0 := by
    intro h
    have eq : linForm v = 0 := (MvPolynomial.map_injective _ (algebraMap k (Alg k)).injective)
      (h.trans (map_zero _).symm)
    apply nv
    funext i
    simpa [linForm,Pi.single_apply,mul_ite] using congrArg (eval (Pi.single i (1:k))) eq
  let gs := ![geometric q, geometric f]
  have eqd : (geometric q).totalDegree = 2 := (geometric_degree q).trans dq
  have efd : (geometric f).totalDegree = 3 := (geometric_degree f).trans df
  have bounds : ∀ i, 1 ≤ (gs i).totalDegree := by
    intro i
    fin_cases i <;> simp [gs,eqd,efd]
  have lead : affineDim (Marmon.locus (Marmon.leadingForms gs)) = ↑(n-2) := by
    simpa [Marmon.locus,Marmon.leadingForms,gs,Fin.forall_fin_two,geometric_top,and_comm] using pair
  have fixed := lastClosure_dim gs (by omega) bounds lead
  dsimp only
  constructor
  · simpa [Marmon.locus,gs,Fin.forall_fin_two,geometric_form,eqd,efd,show n+1-2=n-1 by omega] using fixed
  intro t
  let fs := ![geometric q,geometric f,P-C t]
  have deg := linearMember_degree P lin nz t
  have pos : ∀ i, 1 ≤ (fs i).totalDegree := by
    intro i
    fin_cases i <;> simp [fs,eqd,efd,deg]
  have top : Marmon.leadingForms fs = ![atInfinity q,atInfinity f,P] := by
    funext i
    fin_cases i <;> simp [Marmon.leadingForms,fs,geometric_top,deg,map_sub,homogeneousComponent_of_mem lin,
      homogeneousComponent_of_mem (isHomogeneous_C (Fin n) t)]
  have forms : (fun i ↦ affinePencilForm (fs i) (fs i).totalDegree) =
      ![geometric (affinePencilForm q 2), geometric (affinePencilForm f 3),
        rename (Fin.castAdd 1) P - C t * X (Fin.last n)] := by
    funext i
    fin_cases i <;> simp [fs,eqd,efd,deg,geometric_form,linearMember P lin]
  have loc (A B D : Poly (Alg k) (n+1)) : Marmon.locus ![A,B,D] = homogeneousSection A B D := by
    ext x
    simp [Marmon.locus,homogeneousSection,Fin.forall_fin_succ]
  have cutDim : affineDim (Marmon.locus (Marmon.leadingForms fs)) = ↑(n-3) := by
    rw [top]
    simpa [Marmon.locus,homogeneousSection,P,Fin.forall_fin_succ] using cut
  have member := lastClosure_dim fs width pos cutDim
  rw [forms,loc,show n+1-3=n-2 by omega] at member
  have defect := lastClosure_defect fs b pos (top.symm ▸ bad)
  exact ⟨member,forms ▸ defect⟩

end DimensionGrowth.Katz
