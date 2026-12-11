/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalBinaryOpen
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalGroundPencil
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalLowHessian
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalSingleTransform
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois

/-! The two simultaneous endpoint conditions of the count for pencils regular modulo the common
radical form a finite Galois-stable deletion in the normal projective line. Its original-field
points impose the common-kernel and active-output tests simultaneously. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
open DimensionGrowth.MovingEightPair
namespace DimensionGrowth.RegularRadical
variable {k : Type} [Field k] {n N m : ℕ}

@[expose] def radicalOutput (P : Pencil k N) (a : Vec k N) : Poly k 2 := ∑ i,a i • P.b i

private theorem output_eval (P : Pencil k N) (a : Vec k N) (t : Vec k 2) :
    eval t (radicalOutput P a)=dot (fun i ↦ eval t (P.b i)) a := by simp [radicalOutput,dot,smul_eq_C_mul,mul_comm]

private theorem output_hom (P : Pencil k N) (a : Vec k N) : (radicalOutput P a).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ (fun i _ ↦ by rw [smul_eq_C_mul];exact (P.bquad i).C_mul _)

private theorem rank_iff_kernel (P : Pencil k N) (dim : m+finrank k P.commonRadical=N) (t : Vec k 2) :
    (P.matrix t).rank=m ↔ (P.matrix t).mulVecLin.ker=P.commonRadical := by
  have stack := Nat.add_right_cancel ((stacked_rank_add_radical P).trans dim.symm)
  refine ⟨fun eq ↦ kernel_of_peak P t (eq.trans stack.symm),fun eq ↦ ?_⟩
  have dims := (P.matrix t).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun,eq] at dims
  exact Nat.add_right_cancel (dims.trans dim.symm)

/-- On the actual normal plane, simultaneous regularity and nonvanishing
of at least one radical output cut out the rational points of an admissible
open. A single nonzero radical-output quadric bounds the deleted directions
together with one maximal minor. -/
theorem normalMask (P : Pencil k N) (pos : 0<m) (dim : m+finrank k P.commonRadical=N)
    (peak : ∃ p : Vec k 2,(P.matrix p).rank=m)
    (live : ∃ a∈P.commonRadical,radicalOutput P a≠0) :
    ∃ (H : Submodule (Alg k) (Vec (Alg k) 2)) (O : Set (Vec (Alg k) 2)),
      admissibleOpen H O (2+(m+2)+1) ∧ ∀ t : Vec k 2,geomGrid O t ↔
        (P.matrix t).mulVecLin.ker=P.commonRadical ∧
          ∃ a∈P.commonRadical,dot (fun i ↦ eval t (P.b i)) a≠0 := by
  let ι := algebraMap k (Alg k)
  let A : Pencil (Alg k) N := ⟨P.M₀.map ι,P.M₁.map ι,P.sym₀.map ι,P.sym₁.map ι,
    fun i ↦ map ι (P.b i),fun i ↦ (P.bquad i).map ι,map ι P.C,P.cubic.map ι⟩
  have member (t : Vec k 2) : A.matrix (extendVec ι t)=(P.matrix t).map ι := by
    ext i j
    change ι (t 0)*ι (P.M₀ i j)+ι (t 1)*ι (P.M₁ i j)=ι (t 0*P.M₀ i j+t 1*P.M₁ i j)
    rw [map_add,map_mul,map_mul]
  have rankEq (t : Vec k 2) : (A.matrix (extendVec ι t)).rank=(P.matrix t).rank := by rw [member,matrixRank_map]
  have stack : (stacked A.M₀ A.M₁).rank=m := by
    change (stacked (P.M₀.map ι) (P.M₁.map ι)).rank=m
    rw [←stacked_map,matrixRank_map]
    exact Nat.add_right_cancel ((stacked_rank_add_radical P).trans dim.symm)
  have dimA := stacked_rank_add_radical A
  rw [stack] at dimA
  obtain ⟨p,rk⟩ := peak
  let q := extendVec ι p
  have rq : (A.matrix q).rank=m := (rankEq p).trans rk
  obtain ⟨D,homD,nzD,all⟩ := regularDirectionMinor A q rq dimA
  let O : Set (Vec (Alg k) 2) := {t | (A.matrix t).rank=m ∧
    ∃ a∈P.commonRadical,eval t (geometric (radicalOutput P a))≠0}
  have origin : (0:Vec (Alg k) 2)∉O := by
    intro inO
    have rk0 := inO.1
    simp only [Pencil.matrix,Pi.zero_apply,zero_smul,add_zero,Matrix.rank_zero] at rk0
    omega
  have cone (a : Alg k) (na : a≠0) (t : Vec (Alg k) 2) : a • t∈O ↔ t∈O := by
    change (_ ∧ _) ↔ _ ∧ _
    rw [Pencil.matrix_smul,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero na)]
    apply and_congr_right; intro _
    apply exists_congr; intro b
    apply and_congr_right; intro _
    have hom : (geometric (radicalOutput P b)).IsHomogeneous 2 := (output_hom P b).map ι
    rw [hom.eval_smul,mul_ne_zero_iff,and_iff_right (pow_ne_zero _ na)]
  have stable (σ : Alg k ≃ₐ[k] Alg k) (t) : extendVec σ.toRingHom t∈O ↔ t∈O := by
    have eq : A.matrix (extendVec σ.toRingHom t)=(A.matrix t).map σ.toRingHom := by
      ext i j
      change σ (t 0)*ι (P.M₀ i j)+σ (t 1)*ι (P.M₁ i j)=σ (t 0*ι (P.M₀ i j)+t 1*ι (P.M₁ i j))
      rw [map_add,map_mul,map_mul,σ.commutes,σ.commutes]
    change (_ ∧ _) ↔ _ ∧ _
    simp only [eq,matrixRank_map,geometricAut_eval,map_ne_zero_iff _ σ.injective]
  have drop : ∃ t : Vec (Alg k) 2,t≠0 ∧ (A.matrix t).rank≠m := by
    by_contra! same
    have nq : q≠0 := by intro z; simp [z,Pencil.matrix] at rq;omega
    have regular : A.regularModRadical := ⟨q,nq,fun x ↦ by
      change x∈(A.matrix q).mulVecLin.ker ↔ _
      rw [(rank_iff_kernel A dimA q).mp rq,Pencil.commonRadical,Submodule.mem_iInf];rfl⟩
    obtain ⟨u,nu,_,big,_⟩ := A.regularModRadical_rankDrop pos (fun t nt ↦ (same t nt).ge) regular
    exact (same u nu).not_gt big
  obtain ⟨u,nu,dropU⟩ := drop
  obtain ⟨a,ha,nonzero⟩ := live
  let B := geometric (radicalOutput P a)
  have hb : B.IsHomogeneous 2 := (output_hom P a).map ι
  have nb : B≠0 := (map_ne_zero_iff _ (MvPolynomial.map_injective ι ι.injective)).mpr nonzero
  obtain ⟨H,adm⟩ := binaryOpen_of_divisor (by omega : 0<m+2) O origin cone stable
    ⟨u,nu,fun hu ↦ dropU hu.1⟩ (D*B) (homD.mul hb) (mul_ne_zero nzD nb) (by
      intro t bad
      rw [map_mul,mul_eq_zero]
      by_contra! both
      exact bad ⟨(rank_iff_kernel A dimA t).mpr (all t both.1),a,ha,both.2⟩)
  refine ⟨H,O,adm,fun t ↦ ?_⟩
  change ((A.matrix (extendVec ι t)).rank=m ∧ _) ↔ _
  rw [rankEq,rank_iff_kernel P dim]
  apply and_congr_right
  intro _
  apply exists_congr;intro b;apply and_congr_right;intro _
  rw [show eval (extendVec ι t) (geometric (radicalOutput P b))=ι (eval t (radicalOutput P b)) from (MvPolynomial.map_eval ι t _).symm,
    map_ne_zero_iff _ ι.injective,output_eval]

end DimensionGrowth.RegularRadical
