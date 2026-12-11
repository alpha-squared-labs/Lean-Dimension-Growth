/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantKernelFlags
public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.FieldTheory.Finiteness

/-! The same two-kernel expansion for the split and Hermitian forms.
Each summand is a character on an affine coset in the original residue
coordinates. Its linear direction is the space of matrices killing the
sum of the two prescribed kernel spaces. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E] {n : ℕ}

noncomputable instance determinantEntrySpacesFintype (E : Type) [Field E] [Fintype E] :
    Fintype (Submodule E (Vec E 3)) :=
  Fintype.ofInjective (fun W : Submodule E (Vec E 3) ↦ (W : Set (Vec E 3))) SetLike.coe_injective

/-- Coefficient for a prescribed entry-field kernel subspace, including
the constant centering term at the zero subspace. -/
def determinantKernelWeight (k E : Type) [Field k] [Fintype k] [Field E] [Fintype E]
    (W : Submodule E (Vec E 3)) : ℂ :=
  (if finrank E W=1 then 1 else 0)-(Fintype.card E : ℂ)*(if finrank E W=2 then 1 else 0)+
    (Fintype.card E : ℂ)^3*(if finrank E W=3 then 1 else 0)-
    (if W=⊥ then (Fintype.card k : ℂ)⁻¹ else 0)

/-- Original rational inputs whose matrices kill a prescribed
entry-field subspace. -/
def determinantKernelSpace (U : Vec k n →ₗ[k] Mat E 3) (B : Submodule E (Vec E 3)) : Submodule k (Vec k n) where
  carrier := {x | B≤(U x).mulVecLin.ker}
  zero_mem' := by
    change B≤(U 0).mulVecLin.ker
    rw [map_zero]
    simp
  add_mem' := by
    intro x y hx hy u hu
    change U (x+y) *ᵥ u=0
    rw [map_add,Matrix.add_mulVec,show U x *ᵥ u=0 from hx hu,show U y *ᵥ u=0 from hy hu,add_zero]
  smul_mem' := by
    intro c x hx u hu
    change U (c • x) *ᵥ u=0
    rw [map_smul,smul_mulVec,show U x *ᵥ u=0 from hx hu,smul_zero]

omit [Fintype k] [Fintype E] in
theorem determinantKernelSpace_sup (U : Vec k n →ₗ[k] Mat E 3) (B D : Submodule E (Vec E 3)) :
    determinantKernelSpace U (B⊔D)=determinantKernelSpace U B ⊓ determinantKernelSpace U D :=
  Submodule.ext fun x ↦ by
    change B⊔D≤(U x).mulVecLin.ker ↔ B≤(U x).mulVecLin.ker ∧ D≤(U x).mulVecLin.ker
    exact sup_le_iff

private theorem flagCountSum (W : Submodule E (Vec E 3)) (r : ℕ) :
    (∑ B : Submodule E (Vec E 3),if finrank E B=r ∧ B≤W then (1:ℂ) else 0)=determinantKernelFlags W r := by
  simp only [Finset.sum_boole,determinantKernelFlags,Nat.card_eq_fintype_card,Fintype.card_subtype]

/-- Decomposition of the centered singular indicator over its entry-field flags. -/
theorem determinant_kernelWeightSum (k : Type) [Field k] [Fintype k] (M : Mat E 3) :
    (if M.det=0 then (1:ℂ) else 0)-(Fintype.card k : ℂ)⁻¹=
      ∑ B : Submodule E (Vec E 3),if B≤M.mulVecLin.ker then determinantKernelWeight k E B else 0 := by
  let W := M.mulVecLin.ker
  let q : ℂ := Fintype.card E
  let c : ℂ := (Fintype.card k : ℂ)⁻¹
  let δ (B : Submodule E (Vec E 3)) (r : ℕ) : ℂ := if finrank E B=r ∧ B≤W then 1 else 0
  have term (B : Submodule E (Vec E 3)) :
      (if B≤W then determinantKernelWeight k E B else 0)=
        δ B 1-q*δ B 2+q^3*δ B 3-(if B=⊥ then c else 0) := by
    by_cases inside : B≤W
    · simp [inside,δ,q,c,determinantKernelWeight]
    · have nz : B≠⊥ := fun zero ↦ inside (zero ▸ bot_le)
      simp [inside,δ,nz]
  rw [determinant_kernelFlagIndicator M]
  change _=∑ B : Submodule E (Vec E 3),if B≤W then determinantKernelWeight k E B else 0
  simp_rw [term]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]
  simp only [δ,flagCountSum,Finset.sum_ite_eq',Finset.mem_univ,ite_true,W,q,c]

theorem matrixPresentation_kernelSum (F : Poly k n) (U : Vec k n →ₗ[k] Mat E 3) (N : Mat E 3)
    (pres : matrixPresentation F U N) (x : Vec k n) :
    centered F Set.univ x=
      ∑ B : Submodule E (Vec E 3),if x∈determinantKernelSpace U B then determinantKernelWeight k E B else 0 := by
  rw [matrixPresentation_centeredFlags F U N pres x,←determinant_kernelFlagIndicator]
  exact determinant_kernelWeightSum k (U x)

/-- Fourier transform of a prescribed kernel pair in original coordinates. -/
def determinantKernelPairFT (ψ : AddChar k ℂ) (U : Vec k n →ₗ[k] Mat E 3) (h l : Vec k n)
    (B D : Submodule E (Vec E 3)) : ℂ :=
  ∑ x : Vec k n,if x∈determinantKernelSpace U B ∧ x+h∈determinantKernelSpace U D then ψ (dot l x) else 0

omit [Fintype E] in
theorem determinantKernelPair_empty (ψ : AddChar k ℂ) (U : Vec k n →ₗ[k] Mat E 3) (h l : Vec k n)
    (B D : Submodule E (Vec E 3))
    (empty : ¬∃ x, x∈determinantKernelSpace U B ∧ x+h∈determinantKernelSpace U D) :
    determinantKernelPairFT ψ U h l B D=0 := by
  unfold determinantKernelPairFT
  exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right (fun hit ↦ empty ⟨x,hit⟩)

omit [Fintype E] in
theorem determinantKernelPair_affine (ψ : AddChar k ℂ) (nt : ψ≠1) (U : Vec k n →ₗ[k] Mat E 3)
    (h l : Vec k n) (B D : Submodule E (Vec E 3)) (x₀ : Vec k n)
    (atB : x₀∈determinantKernelSpace U B) (atD : x₀+h∈determinantKernelSpace U D) :
    let V := determinantKernelSpace U (B⊔D)
    determinantKernelPairFT ψ U h l B D=ψ (dot l x₀)*
      (if ∀ y∈V,dot l y=0 then (Fintype.card k : ℂ)^finrank k V else 0) := by
  intro V
  let f := (dotProductEquiv k (Fin n) l).comp V.subtype
  have trivial : f=0 ↔ ∀ y∈V,dot l y=0 :=
    ⟨fun zero y hy ↦ DFunLike.congr_fun zero ⟨y,hy⟩,fun van ↦ LinearMap.ext fun y ↦ van y.val y.2⟩
  let phase (x : Vec k n) : ℂ := if x∈determinantKernelSpace U B ∧ x+h∈determinantKernelSpace U D then ψ (dot l x) else 0
  have shift (y : Vec k n) : phase (y+x₀)=ψ (dot l x₀)*(if y∈V then ψ (dot l y) else 0) := by
    have base : y+x₀∈determinantKernelSpace U B ∧ y+x₀+h∈determinantKernelSpace U D ↔ y∈V := by
      rw [add_assoc,(determinantKernelSpace U B).add_mem_iff_left atB,(determinantKernelSpace U D).add_mem_iff_left atD]
      exact (show y∈determinantKernelSpace U B ⊓ determinantKernelSpace U D ↔ y∈V from
        (determinantKernelSpace_sup U B D).symm ▸ Iff.rfl)
    simp only [phase,base]
    by_cases hit : y∈V
    · simp only [hit,ite_true]
      change ψ (l ⬝ᵥ (y+x₀))=_
      rw [dotProduct_add,AddChar.map_add_eq_mul,mul_comm]
      rfl
    · simp [hit]
  have subSum : (∑ y : Vec k n,if y∈V then ψ (dot l y) else 0)=∑ y : V,ψ (f y) := by
    rw [←Finset.sum_filter]
    exact Finset.sum_subtype _ (p:=fun y ↦ y∈V) (fun _ ↦ by simp) _
  change (∑ x,phase x)=_
  rw [←Equiv.sum_comp (Equiv.addRight x₀) phase]
  change (∑ y : Vec k n,phase (y+x₀))=_
  simp_rw [shift,←Finset.mul_sum,subSum,sum_char_linear ψ nt,Module.card_eq_pow_finrank (K:=k) (V:=V),Nat.cast_pow,trivial]

/-- The common analytic reduction for both rational forms. Finite
sums over the two kernel flags carry their exact incidence coefficients. -/
theorem matrixPresentation_kernelPairExpansion (F : Poly k n) (U : Vec k n →ₗ[k] Mat E 3) (N : Mat E 3)
    (pres : matrixPresentation F U N) (ψ : AddChar k ℂ) (h l : Vec k n) :
    correlationFT ψ (centered F Set.univ) h l=
      ∑ B : Submodule E (Vec E 3),∑ D : Submodule E (Vec E 3),
        (determinantKernelWeight k E B*determinantKernelWeight k E D)*determinantKernelPairFT ψ U h l B D := by
  let w := determinantKernelWeight k E
  let one (B : Submodule E (Vec E 3)) (x : Vec k n) : ℂ := if x∈determinantKernelSpace U B then w B else 0
  have exp (x : Vec k n) : centered F Set.univ x=∑ B,one B x := matrixPresentation_kernelSum F U N pres x
  have term (x : Vec k n) (B D : Submodule E (Vec E 3)) :
      one B x*one D (x+h)*ψ (dot l x)=(w B*w D)*
        (if x∈determinantKernelSpace U B ∧ x+h∈determinantKernelSpace U D then ψ (dot l x) else 0) := by
    by_cases b : x∈determinantKernelSpace U B <;> by_cases d : x+h∈determinantKernelSpace U D <;> simp [one,b,d]
  unfold correlationFT singleFT
  simp_rw [exp]
  simp_rw [mul_comm (∑ D,one D (_+h)) (∑ B,one B _),Finset.sum_mul,Finset.mul_sum,Finset.sum_mul,term]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro B _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro D _
  exact (Finset.mul_sum ..).symm

end DimensionGrowth
