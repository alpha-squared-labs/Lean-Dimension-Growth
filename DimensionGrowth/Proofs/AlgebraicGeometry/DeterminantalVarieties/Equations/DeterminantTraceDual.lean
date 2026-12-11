/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantSectionPresentations
import Mathlib.Data.Matrix.Basis
import Mathlib.FieldTheory.Finite.Basic

/-! All original frequencies of a full determinant model have
trace representatives in the same split or Hermitian matrix space.
This identifies the complete frequency line used in `Claim.determinantCosets` with
matrices at which `Claim.matrixCorrelation` applies. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Algebra k E]

private theorem rationalAdj_add (A B : Mat E 3) :
    frobeniusAdj (k:=k) (A+B)=frobeniusAdj (k:=k) A+frobeniusAdj (k:=k) B := by
  ext i j
  exact (FiniteField.frobeniusAlgHom k E).map_add (A j i) (B j i)

private theorem rationalAdj_sub (A B : Mat E 3) :
    frobeniusAdj (k:=k) (A-B)=frobeniusAdj (k:=k) A-frobeniusAdj (k:=k) B := by
  ext i j
  exact (FiniteField.frobeniusAlgHom k E).map_sub (A j i) (B j i)

private theorem rationalAdj_smul (c : k) (A : Mat E 3) :
    frobeniusAdj (k:=k) (c • A)=c • frobeniusAdj (k:=k) A := by
  ext i j
  exact (FiniteField.frobeniusAlgHom k E).toLinearMap.map_smul c (A j i)

private theorem rationalAdj_single (i j : Fin 3) (a : E) :
    frobeniusAdj (k:=k) (Matrix.single i j a)=Matrix.single j i (a^Fintype.card k) := by
  change ((Matrix.single i j a).map (FiniteField.frobeniusAlgHom k E))ᵀ=_
  rw [Matrix.map_single,Matrix.transpose_single]
  rfl

/-- Nondegeneracy of the trace product on the rational Hermitian
space. For an off-diagonal entry, the two corresponding matrix units
detect twice the norm of that entry. -/
theorem hermitianTrace_nondegenerate [NeZero (2:E)] (A : Mat E 3)
    (fixed : frobeniusAdj (k:=k) A=A)
    (van : ∀ M : Mat E 3, frobeniusAdj (k:=k) M=M → (A*M).trace=0) : A=0 := by
  have entry (i j : Fin 3) : (A i j)^Fintype.card k=A j i := congrFun (congrFun fixed j) i
  ext i j
  let M := Matrix.single i j (A i j)+Matrix.single j i (A j i)
  have rational : frobeniusAdj (k:=k) M=M := by
    simp only [M,rationalAdj_add,rationalAdj_single,entry]
    exact add_comm .. 
  have eq := van M rational
  simp only [M,mul_add,trace_add,trace_mul_single,op_smul_eq_smul,smul_eq_mul] at eq
  have prod : (2:E)*(A i j*A j i)=0 := by linear_combination eq
  rcases mul_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (NeZero.ne _)) with hit|hit
  · exact hit
  · rw [←entry j i,hit,zero_pow (by positivity : Fintype.card k≠0)]
    rfl

/-- Surjectivity of the rational trace pairing onto the whole original
dual for both presentations in `Claim.formsOfDeterminant`. -/
theorem matrixPresentation_dualTrace [NeZero (2:E)] (G : Poly k 9) (V : Vec k 9 →ₗ[k] Mat E 3)
    (pres : matrixPresentation G V 0) (degree : finrank k E=1 ∨ finrank k E=2) (w : Vec k 9) :
    ∃ A : Mat E 3, (finrank k E=2 → frobeniusAdj (k:=k) A=A) ∧
      ∀ y, algebraMap k E (dot w y)=(A*V y).trace := by
  have inside (a : Vec k 9) : finrank k E=2 → frobeniusAdj (k:=k) (V a)=V a := by
    have mem : V a∈Set.range V := ⟨a,rfl⟩
    rw [pres.2.1] at mem
    exact mem.1
  choose freq matchFreq using fun a : Vec k 9 ↦ matrixPresentation_traceFrequency G V 0 pres degree (V a) (inside a)
  have inj : Function.Injective freq := by
    intro a b eq
    have van (M : Mat E 3) (rational : finrank k E=2 → frobeniusAdj (k:=k) M=M) :
        ((V a-V b)*M).trace=0 := by
      have mem : M∈Set.range V := by rw [pres.2.1]; exact ⟨rational,by simp⟩
      obtain ⟨y,rfl⟩ := mem
      rw [sub_mul,trace_sub,←matchFreq,←matchFreq,eq,sub_self]
    apply pres.1
    apply sub_eq_zero.mp
    rcases degree with one|two
    · apply Matrix.ext_iff_trace_mul_right.mpr
      intro M
      simpa using van M (fun h ↦ (show False by omega).elim)
    · apply hermitianTrace_nondegenerate (k:=k) (V a-V b)
        (by rw [rationalAdj_sub,inside a two,inside b two])
      exact fun M fixed ↦ van M (fun _ ↦ fixed)
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective inj w
  exact ⟨V a,inside a,ha ▸ matchFreq a⟩

/-- Actual matrices of a lifted frequency line. For each original
frequency, every scalar in the orthogonality average has both the
matrix reality and the trace identity required by `Claim.matrixCorrelation`. -/
theorem determinantPresentations_traceLine [NeZero (2:E)] (F : Poly k 8) (G : Poly k 9)
    (U : Vec k 8 →ₗ[k] Mat E 3) (V : Vec k 9 →ₗ[k] Mat E 3) (N : Mat E 3)
    (sectionModel : matrixPresentation F U N) (fullModel : matrixPresentation G V 0)
    (degree : finrank k E=1 ∨ finrank k E=2) (ψ : AddChar k ℂ) (nt : ψ≠1) :
    ∃ (I : Vec k 8 →ₗ[k] Vec k 9) (ν : Vec k 9), Function.Injective I ∧ ν≠0 ∧
      (∀ x, V (I x)=U x) ∧ ∀ l : Vec k 8, ∃ (w : Vec k 9) (A : Mat E 3),
        (∀ B, quotientFourierFrequency I B=l ↔ ∃ t : k, B=w+t • ν) ∧
        (∀ t : k, (finrank k E=2 → frobeniusAdj (k:=k) (A+t • N)=A+t • N) ∧
          ∀ y, algebraMap k E (dot (w+t • ν) y)=((A+t • N)*V y).trace) ∧
        ∀ h, correlationFT ψ (centered F Set.univ) h l =
          (Fintype.card k : ℂ)⁻¹ * ∑ t : k, correlationFT ψ (centered G Set.univ) (I h) (w+t • ν) := by
  obtain ⟨I,ν,inj,nz,over,normal,all⟩ :=
    determinantPresentations_correlationAverage F G U V N sectionModel fullModel degree ψ nt
  refine ⟨I,ν,inj,nz,over,fun l ↦ ?_⟩
  obtain ⟨w,fibre,average⟩ := all l
  obtain ⟨A,fixed,trace⟩ := matrixPresentation_dualTrace G V fullModel degree w
  refine ⟨w,A,fibre,fun t ↦ ⟨fun two ↦ ?_,fun y ↦ ?_⟩,average⟩
  · rw [rationalAdj_add,rationalAdj_smul,fixed two,sectionModel.2.2.1 two]
  · change algebraMap k E ((w+t • ν) ⬝ᵥ y)=_
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul,map_add,map_mul,add_mul,smul_mul_assoc,trace_add,trace_smul]
    change algebraMap k E (dot w y)+algebraMap k E t*algebraMap k E (dot ν y)=_
    rw [trace,normal,Algebra.smul_def]

end DimensionGrowth
