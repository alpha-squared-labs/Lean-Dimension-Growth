/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoDoubleFactor
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.FullBinaryOutputDeterminant
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianSamples
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! At transverse rank three the polars of the radical give the
entire space of symmetric binary forms on the ambient quotient by S.
Their joint kernel is the full vertex in the original coordinates. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

private theorem radicalBinary_tensor {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (A S : Submodule k (Vec k n)) (width : finrank k S+2=n)
    (rad : ∀ a∈A, ∀ s∈S, hessian F a *ᵥ s=0) :
    ∃ (B : Matrix (Fin 2) (Fin n) k) (U : Matrix (Fin 3) (Fin n) k),
      Function.Surjective B.mulVec ∧ B.mulVecLin.ker=S ∧
      ∀ a∈A, ∀ x y : Vec k n, x ⬝ᵥ hessian F a *ᵥ y =
        (B *ᵥ x) ⬝ᵥ binarySymmetricEntries (U *ᵥ a) *ᵥ (B *ᵥ y) := by
  have dim := S.finrank_quotient_add_finrank
  rw [finrank_fin_fun] at dim
  let q := (finBasisOfFinrankEq k (Vec k n ⧸ S) (show finrank k (Vec k n ⧸ S)=2 by omega)).equivFun
  let L := q.toLinearMap.comp S.mkQ
  let B := L.toMatrix'
  have onto : Function.Surjective L := q.surjective.comp S.mkQ_surjective
  have ker (v : Vec k n) : L v=0 ↔ v∈S := by
    change q (S.mkQ v)=0 ↔ _
    rw [q.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero S
  obtain ⟨J,inv⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let X (i : Fin 2) := J (Pi.single i 1)
  let U := binaryHessianRows F X
  have bval (v : Vec k n) : B *ᵥ v=L v := L.toMatrix'_mulVec v
  refine ⟨B,U,fun t ↦ by obtain ⟨v,eq⟩ := onto t; exact ⟨v,(bval v).trans eq⟩,
    Submodule.ext fun x ↦ (show B *ᵥ x=0 ↔ x∈S by rw [bval,ker]),?_⟩
  intro a ha x y
  have reduce (v : Vec k n) : hessian F a *ᵥ v=hessian F a *ᵥ J (L v) := by
    have rest : v-J (L v)∈S := (ker _).mp (by rw [map_sub,show L (J (L v))=L v from DFunLike.congr_fun inv _,sub_self])
    have zero := rad a ha _ rest
    rwa [mulVec_sub,sub_eq_zero] at zero
  have expand (t : Vec k 2) : J t=t 0 • X 0+t 1 • X 1 := by
    have eq : t=t 0 • Pi.single 0 1+t 1 • Pi.single 1 1 := by ext j; fin_cases j <;> simp
    exact (congrArg J eq).trans (by rw [map_add,map_smul,map_smul])
  have triple (i j : Fin 2) : (hessian F (X i) *ᵥ X j) ⬝ᵥ a=X i ⬝ᵥ hessian F a *ᵥ X j :=
    (dotProduct_comm ..).trans (cubicHessian_triple_swap hom ..)
  have out : U *ᵥ a=![X 0 ⬝ᵥ hessian F a *ᵥ X 0,X 0 ⬝ᵥ hessian F a *ᵥ X 1,
      X 1 ⬝ᵥ hessian F a *ᵥ X 1] := by
    ext i
    fin_cases i
    · exact triple 0 0
    · exact triple 0 1
    · exact triple 1 1
  calc
    _ = J (L y) ⬝ᵥ hessian F a *ᵥ x := (congrArg (x ⬝ᵥ ·) (reduce y)).trans (hessian_isSymm F a).dotProduct_mulVec_comm
    _ = J (L x) ⬝ᵥ hessian F a *ᵥ J (L y) := (congrArg (J (L y) ⬝ᵥ ·) (reduce x)).trans (hessian_isSymm F a).dotProduct_mulVec_comm
    _ = _ := by
      rw [expand,expand,bval,bval,out]
      simp only [mulVec_add,mulVec_smul,add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_smul,
        smul_eq_mul,(hessian_isSymm F a).dotProduct_mulVec_comm (x:=X 1) (y:=X 0)]
      simp [binarySymmetricEntries,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
      ring

/-- The three rational output rows have common kernel V inside A.
Rank-nullity forces exactly eight effective variables in this branch. -/
theorem codimTwo_rankThreeCoordinates {K : Type} [Field K] [CharZero K] {n : ℕ} {F : Poly K n}
    (geo : geoForm 3 F) (essential : 8≤effective F) {H : Submodule K (Vec K n)}
    {A S : Submodule (Alg K) (Vec (Alg K) n)}
    (flag : normalFlag (geometric F) A S (baseSpace H) 3) (width : finrank (Alg K) S+2=n) :
    let D := planeFieldPoints K A
    let Z := planeFieldPoints K S
    effective F=8 ∧ finrank K D+5=n ∧
    ∃ (B : Matrix (Fin 2) (Fin n) K) (U : Matrix (Fin 3) (Fin n) K),
      Function.Surjective B.mulVec ∧ B.mulVecLin.ker=Z ∧
      (∀ t : Vec K 3, ∃ a∈D, U *ᵥ a=t) ∧
      (∀ a, a∈kernelSpace F ↔ a∈D ∧ U *ᵥ a=0) ∧
      ∀ a∈D, ∀ x y : Vec K n, x ⬝ᵥ hessian F a *ᵥ y =
        (B *ᵥ x) ⬝ᵥ binarySymmetricEntries (U *ᵥ a) *ᵥ (B *ᵥ y) := by
  intro D Z
  obtain ⟨ds,da⟩ := codimTwoFlag_groundSpaces geo flag width
  have dz : finrank K Z=finrank (Alg K) S := by rw [←ds,baseSpace_finrank]
  have dd : finrank K D=finrank (Alg K) A := by rw [←da,baseSpace_finrank]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rk⟩ := ‹normalFlag (geometric F) A S (baseSpace H) 3›
  let ι := algebraMap K (Alg K)
  have rad (a : Vec K n) (ha : a∈D) (s : Vec K n) (hs : s∈Z) : hessian F a *ᵥ s=0 := by
    have z := normalFlag_radicalHessian (geo.1.map ι) flag (show ι ∘ a∈A from ha) _ (show ι ∘ s∈S from hs)
    have mat : (hessian F a).map ι=hessian (geometric F) (ι ∘ a) :=
      Matrix.ext fun i j ↦ (hessianSamples_map ι F a i j).symm
    funext i
    apply ι.injective
    rw [ι.map_mulVec,mat]
    exact (congrFun z i).trans ι.map_zero.symm
  obtain ⟨B,U,sur,ker,tensor⟩ := radicalBinary_tensor geo.1 D Z (by omega) rad
  let N := U.mulVecLin.comp D.subtype
  let V := N.ker.map D.subtype
  have mem (v : Vec K n) : v∈V ↔ v∈D ∧ U *ᵥ v=0 := by
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property,hx⟩
    · rintro ⟨hd,zero⟩
      exact ⟨⟨v,hd⟩,zero,rfl⟩
  let P := Fintype.linearCombination K (fun i ↦ pderiv i F)
  have kv : kernelSpace F=P.ker := by rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq]
  have sub : V≤kernelSpace F := by
    intro v hv
    obtain ⟨vd,zero⟩ := (mem v).mp hv
    rw [kv,← cubicHessianMap_ker geo.1]
    apply LinearMap.mem_ker.mpr
    rw [cubicHessianMap_apply geo.1]
    ext i j
    have test := tensor v vd (Pi.single i 1) (Pi.single j 1)
    have zmat : binarySymmetricEntries (0 : Vec K 3)=0 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    simpa only [zero,zmat,zero_mulVec,dotProduct_zero,single_one_dotProduct,mulVec_single_one,Matrix.col_apply,Matrix.zero_apply] using test
  have vt := Submodule.finrank_mono sub
  have full : effective F+finrank K (kernelSpace F)=n := kv ▸ (vertex_kernel_rank F).2
  have count := N.finrank_range_add_finrank_ker
  have kr : finrank K V=finrank K N.ker := Submodule.finrank_map_subtype_eq ..
  have maxRank := N.range.finrank_le
  rw [finrank_fin_fun] at maxRank
  have all : Function.Surjective N := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (by rw [finrank_fin_fun]; omega))
  have eq : V=kernelSpace F := Submodule.eq_of_le_of_finrank_eq sub (by omega)
  exact ⟨by omega,by omega,B,U,sur,ker,fun t ↦ by obtain ⟨v,hv⟩ := all t; exact ⟨v.val,v.property,hv⟩,
    eq ▸ mem,tensor⟩

end DimensionGrowth
