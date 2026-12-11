/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.PolynomialPhaseClosedPoints
public import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.PolynomialPhaseLFunction
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierPlaneCurves
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Tactic

/-! The sharp one-variable Weil estimate in every degree prime to the
characteristic. The weak Artin–Schreier estimates hold over every
extension with the same constant for the fixed characteristic and
degree. The monic Euler polynomial improves that constant to d−1. -/

public noncomputable section
open Polynomial Finset
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]
attribute [local instance] monicPhaseFintype

omit [Fintype k] in
private theorem scalarPolynomial_degree (f : Polynomial k) :
    ((MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm f).totalDegree=f.natDegree := by
  let F := (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm f
  apply le_antisymm
  · apply Finset.sup_le
    intro m hm
    have nz := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_uniqueAlgEquiv_symm] at nz
    have le := Polynomial.le_natDegree_of_ne_zero nz
    rw [Finsupp.unique_single m]
    simpa using le
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_contra nz
    have mem : Finsupp.single (0:Fin 1) i ∈ F.support := MvPolynomial.mem_support_iff.mpr (by
      rw [show F=(MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm f from rfl,
        MvPolynomial.coeff_uniqueAlgEquiv_symm,show (default:Fin 1)=0 from Subsingleton.elim ..,Finsupp.single_eq_same]
      exact nz)
    have lb := MvPolynomial.le_totalDegree mem
    change (Finsupp.single (0:Fin 1) i).degree≤F.totalDegree at lb
    rw [Finsupp.degree_single] at lb
    exact hi.not_ge lb

private theorem scalarPhase_euler (ψ : AddChar k ℂ) (f : Polynomial k) (r : ℕ) :
    ((r+1:ℕ):ℂ)*polynomialPhaseLCoeff ψ f (r+1) =
      phaseClosedPointCoeff (polynomialPhaseWeight ψ f) (r+1)+
        ∑ i : Fin r,polynomialPhaseLCoeff ψ f (r-i.val)*phaseClosedPointCoeff (polynomialPhaseWeight ψ f) (i.val+1) := by
  let T := phaseClosedPointCoeff (polynomialPhaseWeight ψ f)
  have coeff (j) : (∑ P : MonicDegreeEq k j,polynomialPhaseWeight ψ f P.val)=polynomialPhaseLCoeff ψ f j := by
    simp only [polynomialPhaseWeight_monic,polynomialPhaseLCoeff]
  have eu := monicWeight_eulerConvolution (polynomialPhaseWeight ψ f) (polynomialPhaseWeight_mul ψ f) (r+1)
  simp only [coeff] at eu
  rw [eu,show Icc 1 (r+1)=insert (r+1) (Icc 1 r) by ext j; simp; omega,
    sum_insert (by simp),Nat.sub_self,polynomialPhaseLCoeff_zero,mul_one]
  congr 1
  symm
  apply sum_bij (fun (i : Fin r) _ ↦ i.val+1)
  · intro i _
    exact mem_Icc.mpr ⟨by omega,by have h := i.isLt; omega⟩
  · intro i _ j _ hj
    exact Fin.ext (by omega)
  · intro j hj
    obtain ⟨lo,hi⟩ := mem_Icc.mp hj
    exact ⟨⟨j-1,by omega⟩,mem_univ _,by dsimp; omega⟩
  · intro i _
    rw [Nat.add_sub_add_right,mul_comm]

/-- The exact degree-dependent constant for the ordinary scalar
polynomial over every finite field, including non-prime fields. -/
theorem polynomialPhase_weilBound (ψ : AddChar k ℂ) (nt : ψ≠1)
    (f : Polynomial k) (primeToChar : (f.natDegree:k)≠0) :
    ‖∑ x : k,ψ (f.eval x)‖≤((f.natDegree-1:ℕ):ℝ)*Real.sqrt (residueSize k) := by
  let p := ringChar k
  have prime := CharP.char_is_prime k p
  have nd : ¬p∣f.natDegree := fun dvd ↦ primeToChar ((CharP.cast_eq_zero_iff k p _).mpr dvd)
  let : Fact p.Prime := ⟨prime⟩
  obtain ⟨C,weak⟩ := polynomialPhase_fixedCharacteristic p f.natDegree prime nd
  apply polynomialPhase_sharp_of_euler ψ nt f primeToChar (phaseClosedPointCoeff (polynomialPhaseWeight ψ f))
    (C:=C) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) _ (scalarPhase_euler ψ f)
  intro j pos
  let : NeZero j := ⟨pos.ne'⟩
  let E := FiniteField.Extension k p j
  let : Fintype E := Fintype.ofFinite _
  have rank : Module.finrank k E=j := FiniteField.finrank_extension k p j
  have char : ringChar E=p := (Algebra.ringChar_eq k E).symm
  let χ := extendChar (E:=E) ψ
  have nontrivial : χ≠1 := by
    obtain ⟨u,hu⟩ := AddChar.ne_one_iff.mp nt
    obtain ⟨x,hx⟩ := Algebra.trace_surjective k E u
    exact AddChar.ne_one_iff.mpr ⟨x,by simpa [χ,extendChar,hx] using hu⟩
  let g := f.map (algebraMap k E)
  let G := (MvPolynomial.uniqueAlgEquiv E (Fin 1)).symm g
  have degree := (scalarPolynomial_degree g).trans (natDegree_map _)
  have estimate := weak E char χ nontrivial G degree
  have eq (x : E) : MvPolynomial.eval (fun _ ↦ x) G=aeval x f := by
    change MvPolynomial.eval₂ (RingHom.id E) (fun _ ↦ x) G=_
    rw [MvPolynomial.eval₂_const_uniqueAlgEquiv_symm,eval₂_id,eval_map_algebraMap]
  have card : Fintype.card E=Fintype.card k^j := by
    simpa only [Nat.card_eq_fintype_card] using FiniteField.natCard_extension k p j
  rw [←rank,polynomialPhase_closedPointTrace E,rank]
  have sqrtPow (n : ℕ) : Real.sqrt ((Fintype.card k:ℝ)^n)=(Real.sqrt (Fintype.card k))^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg _) n),ih,pow_succ]
  simpa only [eq,residueSize,card,Nat.cast_pow,sqrtPow,χ,extendChar,AddChar.coe_mk] using estimate

/-- The complete WEIL1 inequality in one original variable, for
every degree prime to the characteristic. -/
theorem univariatePolynomial_phase_bound (ψ : AddChar k ℂ) (nt : ψ≠1)
    (F : Poly k 1) (primeToChar : (F.totalDegree:k)≠0) :
    ‖phaseSum ψ Set.univ (fun x ↦ MvPolynomial.eval x F)‖≤
      ((F.totalDegree-1:ℕ):ℝ)*Real.sqrt (residueSize k) := by
  let f := MvPolynomial.uniqueAlgEquiv k (Fin 1) F
  have deg : f.natDegree=F.totalDegree := by
    simpa only [f,AlgEquiv.symm_apply_apply] using (scalarPolynomial_degree f).symm
  have h := polynomialPhase_weilBound ψ nt f (by rwa [deg])
  rw [deg] at h
  let e : (Fin 1 → k) ≃ k := Equiv.funUnique (Fin 1) k
  have sum : phaseSum ψ Set.univ (fun x ↦ MvPolynomial.eval x F)= ∑ x : k, ψ (f.eval x) := by
    simp only [phaseSum,Set.mem_univ,ite_true]
    exact Fintype.sum_equiv e _ _ (fun x ↦ congrArg ψ (MvPolynomial.eval₂_uniqueAlgEquiv (φ:=RingHom.id k) (a:=x)).symm)
  rwa [sum]

/-- In any number of variables an affine change defined over the
summation field may separate the entire phase, including its lower
terms. The product then has the sharp WEIL1 coefficient in every
prime-to-characteristic degree. -/
theorem affinelySeparatedPolynomial_phase_bound {m : ℕ} (ψ : AddChar k ℂ) (nt : ψ≠1)
    (F : Poly k m) (primeToChar : (F.totalDegree:k)≠0)
    (e : Vec k m ≃ᵃ[k] Vec k m) (w : k) (f : Fin m → Polynomial k)
    (degrees : ∀ i,(f i).natDegree=F.totalDegree)
    (split : ∀ x,MvPolynomial.eval (e x) F=w+∑ i,(f i).eval (x i)) :
    ‖phaseSum ψ Set.univ (fun x ↦ MvPolynomial.eval x F)‖≤
      ((F.totalDegree-1:ℕ):ℝ)^m*residueSize k^((m:ℝ)/2) := by
  have additive (g : Fin m → k) (s : Finset (Fin m)) : ψ (∑ i∈s,g i)=∏ i∈s,ψ (g i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [hi,ψ.map_add_eq_mul,ih]
  have factor : phaseSum ψ Set.univ (fun x ↦ MvPolynomial.eval x F)=
      ψ w*∏ i,∑ t : k,ψ ((f i).eval t) := by
    simp only [phaseSum,Set.mem_univ,ite_true]
    rw [←e.toEquiv.sum_comp (fun x ↦ ψ (MvPolynomial.eval x F))]
    change (∑ x : Vec k m,ψ (MvPolynomial.eval (e x) F))=_
    simp only [split,ψ.map_add_eq_mul,additive,←Finset.mul_sum]
    exact congrArg (fun z : ℂ ↦ ψ w*z) (Fintype.prod_sum (fun i t ↦ ψ ((f i).eval t))).symm
  rw [factor,norm_mul,AddChar.norm_apply,one_mul,norm_prod]
  calc
    _ ≤ ∏ _i : Fin m, ((F.totalDegree-1:ℕ):ℝ)*Real.sqrt (residueSize k) := Finset.prod_le_prod₀
          (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ by
            simpa only [degrees i] using polynomialPhase_weilBound ψ nt (f i) (by rwa [degrees i]))
    _ = _ := by
          simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow]
          rw [Real.sqrt_eq_rpow,←Real.rpow_natCast (residueSize k^(1/(2:ℝ))) m,
            ←Real.rpow_mul (show 0≤residueSize k from Nat.cast_nonneg _)]
          congr 2
          ring

end DimensionGrowth
