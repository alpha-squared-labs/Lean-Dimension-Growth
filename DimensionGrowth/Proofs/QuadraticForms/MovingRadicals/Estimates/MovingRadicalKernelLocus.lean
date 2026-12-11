/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalEndpointDivisor
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilDisplacementRankStrata
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalLowHessian

/-! Tangent displacements killed by some nonzero moving-pencil member.
There is one parameter on the generic locus. The exceptional members
are finitely many and are counted at their own ranks. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.MovingRadical
variable {k : Type} [Field k] [IsAlgClosed k] {N r : ℕ}

private theorem affineKernelChart (P : Pencil k N) (I : Fin r ↪ Fin N) :
    dimAtMost {x : Vec k N | ∃ y : k,
      ((P.matrix ![y,1]).submatrix I I).det≠0 ∧ (P.matrix ![y,1]) *ᵥ x=0} (1+(N-r) : ℕ) := by
  let A : Mat (Poly k (N+1)) N := fun i j ↦ X (Fin.last N)*C (P.M₀ i j)+C (P.M₁ i j)
  let V : Vec (Poly k (N+1)) N := fun i ↦ X (i.castAdd 1)
  let U : Chart k (N+1) := ⟨List.ofFn (A *ᵥ V),[(A.submatrix I I).det]⟩
  have value (z : Vec k (N+1)) : A.map (eval z) = P.matrix ![z (Fin.last N),1] := by
    ext i j
    change eval z (X (Fin.last N)*C (P.M₀ i j)+C (P.M₁ i j))=_
    simp [Pencil.matrix]
  have on (x : Vec k N) (v : Vec k 1) : Fin.append x v∈U.carrier ↔
      ((P.matrix ![v 0,1]).submatrix I I).det≠0 ∧ (P.matrix ![v 0,1]) *ᵥ x=0 := by
    let z := Fin.append x v
    have last : z (Fin.last N)=v 0 := Fin.append_right x v 0
    have a := (value z).trans (by rw [last])
    have d : eval z (A.submatrix I I).det=((P.matrix ![v 0,1]).submatrix I I).det := by
      rw [RingHom.map_det,←a];rfl
    have vq : (eval z) ∘ V=x := funext fun i ↦ (eval_X _).trans (Fin.append_left x v i)
    have eq : (eval z) ∘ (A *ᵥ V)=(P.matrix ![v 0,1]) *ᵥ x := by
      funext i
      change eval z ((A *ᵥ V) i)=_
      rw [RingHom.map_mulVec]
      exact congrFun (congrArg₂ Matrix.mulVec a vq) i
    change (∀ f∈List.ofFn (A *ᵥ V),eval z f=0) ∧ (∀ f∈[(A.submatrix I I).det],eval z f≠0) ↔ _
    simp only [List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff,List.mem_singleton,
      forall_eq,d]
    exact ⟨fun h ↦ ⟨h.2,eq ▸ funext h.1⟩,fun h ↦ ⟨fun i ↦ congrFun (eq.trans h.2) i,h.1⟩⟩
  obtain ⟨b,small⟩ := U.exists_bound
  have all : dimAtMost U.carrier (1+(N-r) : ℕ) := by
    apply incidence_dimension_over_tail (d:=1) (e:=N-r) U.carrier ⟨_,Chart.complexity_carrier small⟩
      Set.univ (Or.inr ⟨1,affineDim_univ 1,le_rfl⟩) (fun _ _ ↦ Set.mem_univ _)
    intro v
    let M := P.matrix ![v 0,1]
    by_cases nz : (M.submatrix I I).det≠0
    · have lower := (flagFrame_rank_iff_minor M r).mpr ⟨I,I,nz⟩
      have dims := M.mulVecLin.finrank_range_add_finrank_ker
      rw [finrank_range_mulVecLin,finrank_fin_fun] at dims
      apply dimAtMost_subset (T:=(M.mulVecLin.ker : Set (Vec k N))) (fun x hx ↦ ((on x v).mp hx).2)
      exact Or.inr ⟨_,subspace_affineDim _,by exact_mod_cast (show finrank k M.mulVecLin.ker≤N-r by omega)⟩
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr (fun x hx ↦ nz ((on x v).mp hx).1))
  let Q : Fin N → Poly k ((N+1)+0) := fun i ↦ X ((i.castAdd 1).castAdd 0)
  apply dimAtMost_subset (T:=parametrizedImage U.carrier Q)
  · rintro x ⟨u,hu⟩
    let v := ![u]
    refine ⟨Fin.append x v,(on x v).mpr hu,Fin.elim0,funext fun i ↦ ?_⟩
    simp [Q]
  · exact dimAtMost_of_affineDim_le _ ((parametrizedImage_dimension U.carrier Q).trans
      (by simpa only [Nat.cast_zero,add_zero] using affineDim_le_of_dimAtMost all))

/-- Over the geometric field, the union of all kernels has codimension at
least three, even when general members themselves have a moving kernel. -/
theorem kernelLocus_dimension (P : Pencil k N) (floor : P.minRank 3) (four : 4≤r)
    (peak : ∃ t : Vec k 2,(P.matrix t).rank=r) :
    dimAtMost {x : Vec k N | ∃ t : Vec k 2,t≠0 ∧ (P.matrix t) *ᵥ x=0} (N-3 : ℕ) := by
  obtain ⟨p,rp⟩ := peak
  have size : r≤N := by simpa only [←rp,Fintype.card_fin] using (P.matrix p).rank_le_card_height
  obtain ⟨I,D,hom,nz,values⟩ := principalChart P ⟨p,rp⟩
  obtain ⟨S,_,lines⟩ := SixRegular.binary_rootLines (by omega : 0<r) hom nz
  let e := (Fintype.equivFin S).symm
  let Z (i : Fin (Fintype.card S)) : Set (Vec k N) := (P.matrix (e i).val.rep).mulVecLin.ker
  let W := {x : Vec k N | ∃ y : k,((P.matrix ![y,1]).submatrix I I).det≠0 ∧ (P.matrix ![y,1]) *ᵥ x=0}
  let inf := (![1,0] : Vec k 2)
  let U : Set (Vec k N) := (P.matrix inf).mulVecLin.ker
  have bound (t : Vec k 2) (nt : t≠0) : dimAtMost ((P.matrix t).mulVecLin.ker : Set (Vec k N)) (N-3 : ℕ) := by
    have dims := (P.matrix t).mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,finrank_fin_fun] at dims
    have lower := floor t nt
    exact Or.inr ⟨_,subspace_affineDim _,by exact_mod_cast (show finrank k (P.matrix t).mulVecLin.ker≤N-3 by omega)⟩
  have infN : inf≠0 := fun eq ↦ one_ne_zero (congrFun eq 0)
  apply dimAtMost_subset (T:=W ∪ U ∪ ⋃ i,Z i)
  · rintro x ⟨t,nt,killed⟩
    by_cases gone : eval t D=0
    · obtain ⟨γ,hγ,inside⟩ := (lines t).mp gone
      rw [γ.submodule_eq,Submodule.mem_span_singleton] at inside
      obtain ⟨c,hc⟩ := inside
      have nc : c≠0 := fun z ↦ nt (hc ▸ (by rw [z,zero_smul]))
      rw [←hc,Pencil.matrix_smul,Matrix.smul_mulVec,smul_eq_zero,or_iff_right nc] at killed
      apply Or.inr
      refine Set.mem_iUnion.mpr ⟨e.symm ⟨γ,hγ⟩,?_⟩
      change (P.matrix (e (e.symm ⟨γ,hγ⟩)).val.rep) *ᵥ x=0
      rwa [e.apply_symm_apply]
    apply Or.inl
    by_cases h : t 1=0
    · have form : t=t 0 • inf := by funext i;fin_cases i <;> simp [inf,h]
      have nc : t 0≠0 := fun hz ↦ nt (form.trans (hz ▸ zero_smul k inf))
      apply Or.inr
      change (P.matrix inf) *ᵥ x=0
      rw [form,Pencil.matrix_smul,Matrix.smul_mulVec,smul_eq_zero,or_iff_right nc] at killed
      exact killed
    · let u := t 0/t 1
      have form : t=t 1 • ![u,1] := by
        funext i;fin_cases i <;> simp [u,div_eq_mul_inv,h,mul_comm,mul_left_comm]
      rw [form,hom.eval_smul] at gone
      rw [form,Pencil.matrix_smul,Matrix.smul_mulVec,smul_eq_zero,or_iff_right h] at killed
      exact Or.inl ⟨u,values _ ▸ right_ne_zero_of_mul gone,killed⟩
  · apply dimAtMost_union (dimAtMost_union _ (bound inf infN)) (dimAtMost_iUnion_fin Z (fun i ↦ bound _ (e i).val.rep_ne_zero))
    apply dimAtMost_of_affineDim_le
    exact (affineDim_le_of_dimAtMost (affineKernelChart P I)).trans (by exact_mod_cast (show 1+(N-r)≤N-3 by omega))

end DimensionGrowth.MovingRadical
