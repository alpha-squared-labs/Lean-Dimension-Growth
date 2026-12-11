/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.SegreSplitAlignedFrequency
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreRulingParameters
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents

/-! Ground-field transport from displacement-adapted binary bases
back to the original split frame. Only invertible linear maps act on
the remaining eight frequencies, uniformly over all finite fields. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k]

private theorem basisAtVector (P : Vec k 2) (np : P≠0) :
    ∃ R : Vec k 2 ≃ₗ[k] Vec k 2,R ![1,0]=P := by
  have existsE : ∃ E : Vec k 2,segreRulingDet P E≠0 := by
    by_cases h : P 0=0
    · have nh : P 1≠0 := fun z ↦ np (funext fun i ↦ by fin_cases i <;> first | exact h | exact z)
      exact ⟨![1,0],by simpa [segreRulingDet] using nh⟩
    · exact ⟨![0,1],by simpa [segreRulingDet] using h⟩
  obtain ⟨E,ind⟩ := existsE
  let T : Vec k 2 →ₗ[k] Vec k 2 := (LinearMap.proj 0).smulRight P+(LinearMap.proj 1).smulRight E
  have inj : Function.Injective T := (injective_iff_map_eq_zero T).mpr fun z eq ↦ by
    obtain ⟨a,b⟩ := rulingBasis_zero P E ind (show z 0 • P+z 1 • E=0 from eq)
    exact funext fun i ↦ by fin_cases i <;> first | exact a | exact b
  let R := LinearEquiv.ofBijective T ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  exact ⟨R,by change (1:k) • P+(0:k) • E=P;simp⟩

private def splitMatrixOfVector : Vec k 4 ≃ₗ[k] Matrix (Fin 2) (Fin 2) k where
  toFun x := of ![![x 0,x 1],![x 2,x 3]]
  invFun A := ![A 0 0,A 0 1,A 1 0,A 1 1]
  left_inv x := funext fun i ↦ by fin_cases i <;> rfl
  right_inv A := by ext i j;fin_cases i <;> fin_cases j <;> rfl
  map_add' x y := by ext i j;fin_cases i <;> fin_cases j <;> rfl
  map_smul' a x := by ext i j;fin_cases i <;> fin_cases j <;> rfl

private def splitMatrixChange (R C : Vec k 2 ≃ₗ[k] Vec k 2) : Matrix (Fin 2) (Fin 2) k ≃ₗ[k] Matrix (Fin 2) (Fin 2) k :=
  let τ := transposeLinearEquiv (Fin 2) (Fin 2) k k
  ((LinearEquiv.piCongrRight fun _ : Fin 2 ↦ C).trans τ).trans
    ((LinearEquiv.piCongrRight fun _ : Fin 2 ↦ R).trans τ.symm)

private theorem splitMatrixChange_pure (R C : Vec k 2 ≃ₗ[k] Vec k 2) (u v : Vec k 2) :
    splitMatrixChange R C (vecMulVec u v)=vecMulVec (R u) (C v) := by
  ext i j
  change R (fun h ↦ C ((vecMulVec u v) h) j) i=R u i*C v j
  have each (h : Fin 2) : C ((vecMulVec u v) h)=u h • C v := C.map_smul (u h) v
  have col : (fun h ↦ C ((vecMulVec u v) h) j)=C v j • u := funext fun h ↦ by rw [each];exact mul_comm ..
  rw [col,map_smul];exact mul_comm ..

private def splitBlocks {f t : ℕ} (R : Vec k f ≃ₗ[k] Vec k f) (C : Vec k t ≃ₗ[k] Vec k t) : Vec k (f+t) ≃ₗ[k] Vec k (f+t) :=
  ((splitEndpointCoordinates k f t).trans (R.prodCongr C)).trans (splitEndpointCoordinates k f t).symm

private theorem splitBlocks_binary (R C : Vec k 2 ≃ₗ[k] Vec k 2) (x y : Vec k 2) :
    splitBlocks R C (segreAxisBlocks false x y)=segreAxisBlocks false (R x) (C y) := by
  have left : front (n:=2) (segreAxisBlocks false x y)=x := funext fun i ↦ by fin_cases i <;> rfl
  have right : back (m:=2) (segreAxisBlocks false x y)=y := funext fun i ↦ by fin_cases i <;> rfl
  change Fin.append (R (front (n:=2) (segreAxisBlocks false x y))) (C (back (m:=2) (segreAxisBlocks false x y)))=_
  rw [left,right]
  funext i;fin_cases i <;> rfl

private theorem splitAdapt (P Y : Vec k 2) (np : P≠0) (ny : Y≠0) :
    ∃ I T : Vec k 4 ≃ₗ[k] Vec k 4,I (segreAlignedShift k)=segreAxisBlocks false P Y ∧
      (∀ x,T (segreFourValues x)=segreFourValues (I x)) ∧ ∀ a,T (segreAlignedOutput a)=a • binarySegre P Y := by
  obtain ⟨R,r⟩ := basisAtVector P np
  obtain ⟨C,c⟩ := basisAtVector Y ny
  let I := splitBlocks R C
  let T := (splitMatrixOfVector.trans (splitMatrixChange R C)).trans splitMatrixOfVector.symm
  have matrix (x y : Vec k 2) : splitMatrixOfVector (segreFourValues (segreAxisBlocks false x y))=vecMulVec x y := by
    ext i j;fin_cases i <;> fin_cases j <;> rfl
  have shift : I (segreAlignedShift k)=segreAxisBlocks false P Y := (splitBlocks_binary R C ![1,0] ![1,0]).trans (congrArg₂ (segreAxisBlocks false) r c)
  have changeQ (x : Vec k 4) : T (segreFourValues x)=segreFourValues (I x) := by
    obtain ⟨u,v,rfl⟩ : ∃ u v : Vec k 2,x=segreAxisBlocks false u v :=
      ⟨![x 0,x 1],![x 2,x 3],funext fun i ↦ by fin_cases i <;> rfl⟩
    rw [show I (segreAxisBlocks false u v)=_ from splitBlocks_binary R C u v]
    apply splitMatrixOfVector.injective
    change splitMatrixOfVector (splitMatrixOfVector.symm (splitMatrixChange R C (splitMatrixOfVector _)))=_
    rw [LinearEquiv.apply_symm_apply,matrix,matrix,splitMatrixChange_pure]
  refine ⟨I,T,shift,changeQ,fun a ↦ ?_⟩
  have eq : segreAlignedOutput a=a • segreFourValues (segreAlignedShift k) := by
    funext i;fin_cases i <;> simp [segreAlignedOutput,segreFourValues,segreAlignedShift]
  rw [eq,map_smul,changeQ,shift];rfl

private def splitPull (A : Vec k 4 ≃ₗ[k] Vec k 4) : Vec k 4 ≃ₗ[k] Vec k 4 :=
  ((dotProductEquiv k (Fin 4)).trans A.dualMap).trans (dotProductEquiv k (Fin 4)).symm

private theorem splitPull_dot (A : Vec k 4 ≃ₗ[k] Vec k 4) (d x : Vec k 4) : dot (splitPull A d) x=dot d (A x) :=
  DFunLike.congr_fun ((dotProductEquiv k (Fin 4)).apply_symm_apply _) x

private theorem splitPairTransport [Fintype k] (ψ : AddChar k ℂ) (I T : Vec k 4 ≃ₗ[k] Vec k 4)
    (form : ∀ x,T (segreFourValues x)=segreFourValues (I x)) (p W d w : Vec k 4) :
    segreSplitPairSum ψ (I p) (T W) d w=segreSplitPairSum ψ p W (splitPull T d) (splitPull I w) := by
  simp only [segreSplitPairSum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [←Equiv.sum_comp I.toEquiv]
  apply Finset.sum_congr rfl fun x _ ↦ ?_
  change (if segrePairOpen (I p) (T W) (b,r,I x) then ψ (segrePairPhase (I p) d w (b,r,I x)) else 0)=_
  simp only [segrePairOpen,segrePairPhase,←I.map_add,←form,T.map_ne_zero_iff,←map_smul T,←map_add T,T.injective.eq_iff,splitPull_dot]

/-- For any two nonzero binary displacements the actual proportional
output estimate holds in the original split frame. Each exceptional
subspace comes from a surjection to three frequency coordinates. The
three surjections are chosen before the additive character. -/
theorem segreSplit_proportionalOutput [Fintype k] {n : ℕ} (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k 4 × Vec k 4))
    (form : ∀ d x,eval (e.symm (d,x)) F=dot d (segreFourValues x)) (P Y : Vec k 2) (np : P≠0) (ny : Y≠0) (a : k) :
    ∃ L : Option Bool → Vec k (4+4) →ₗ[k] Vec k 3,(∀ o,Function.Surjective (L o)) ∧
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ h l : Vec k n,(e h).2=segreAxisBlocks false P Y → -normalCovector e l=a • binarySegre P Y →
      let S := scalarPiece ψ F {x | segreFourValues (e x).2≠0} (fun _ _ b r ↦ b*r*(b+r)≠0) h l
      ‖S‖≤3*(residueSize k)^5 ∧ ((∀ o,o=none ∨ a≠0 → L o (Fin.append (e h).1 (tangentCovector e l))≠0) → ‖S‖≤24*(residueSize k)^4) := by
  obtain ⟨I,T,sh,tr,freq⟩ := splitAdapt P Y np ny
  let J := splitBlocks (splitPull T) (splitPull I)
  let L (o : Option Bool) := (segreAlignedFrequency a o).comp J.toLinearMap
  refine ⟨L,fun o ↦ (segreAlignedFrequency_onto a o).comp J.surjective,?_⟩
  intro ψ nt h l shift out S
  let d := (e h).1
  let w := tangentCovector e l
  let q := residueSize k
  let B := segreSplitPairSum ψ (segreAlignedShift k) (segreAlignedOutput a) (splitPull T d) (splitPull I w)
  have norm : ‖S‖=q^2*‖B‖ := by
    dsimp only [S]
    rw [segreSplit_scalarPiece_coordinates F e form ψ nt h l,shift,out,norm_mul,norm_pow,Complex.norm_natCast]
    change q^2*‖segreSplitPairSum ψ (segreAxisBlocks false P Y) (a • binarySegre P Y) d w‖=_
    rw [←sh,←freq,splitPairTransport ψ I T tr]
  have coeff (o : Option Bool) : L o (Fin.append d w)=segreAlignedTwist a (splitPull T d) (splitPull I w) o := by
    change segreAlignedTwist a (front (J (Fin.append d w))) (back (J (Fin.append d w))) o=_
    have image : J (Fin.append d w)=Fin.append (splitPull T d) (splitPull I w) := by
      change Fin.append (splitPull T (front _)) (splitPull I (back _))=_
      rw [show front (Fin.append d w)=d from funext (Fin.append_left d w),show back (Fin.append d w)=w from funext (Fin.append_right d w)]
    rw [image,show front (Fin.append (splitPull T d) (splitPull I w))=_ from funext (Fin.append_left _ _),
      show back (Fin.append (splitPull T d) (splitPull I w))=_ from funext (Fin.append_right _ _)]
  have bound := segreSplitAligned_pairBound ψ nt a (splitPull T d) (splitPull I w)
  rw [norm]
  exact ⟨(mul_le_mul_of_nonneg_left bound.1 (sq_nonneg q)).trans_eq (by change q^2*(3*q^3)=3*q^5;ring),
    fun active ↦ (mul_le_mul_of_nonneg_left (bound.2 (fun o h ↦ (coeff o) ▸ active o h)) (sq_nonneg q)).trans_eq
      (by change q^2*(24*q^2)=24*q^4;ring)⟩

end DimensionGrowth
