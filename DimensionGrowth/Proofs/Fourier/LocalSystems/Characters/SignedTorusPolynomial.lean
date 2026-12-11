/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScaleCurve
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilOddScaleChart
import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerTwistSums
import Mathlib.Tactic
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Square-root cancellation for a quadratic character against a polynomial
in a coordinate and its inverse, with a uniform bound on the degree. -/

public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.RegularPencil

variable {k : Type} [Field k]

private def invPair (x : k) : Vec k 2 := ![x,x⁻¹]

private theorem torus_coord {x : Vec k 2} (hx : x∈torus k) : x 0≠0 ∧ x=invPair (x 0) := by
  change x 0*x 1=1 at hx
  refine ⟨fun h ↦ by simp [h] at hx,?_⟩
  have h := eq_inv_of_mul_eq_one_right hx
  funext i
  fin_cases i <;> simp [invPair,h]

private def torusNumerator (P : Poly k 2) (D : ℕ) : Polynomial k :=
  ∑ m ∈ P.support,Polynomial.C (P.coeff m)*Polynomial.X^(m 0+D-m 1)

private theorem torusNumerator_eval (P : Poly k 2) (D : ℕ) (deg : P.totalDegree≤D) {x : k} (nx : x≠0) :
    (torusNumerator P D).eval x=x^D*eval (invPair x) P := by
  change Polynomial.evalRingHom x (torusNumerator P D)=_
  rw [torusNumerator,map_sum,eval_eq',mul_sum]
  apply sum_congr rfl
  intro m hm
  have le := (monomial_le_degreeOf 1 hm).trans ((degreeOf_le_totalDegree P 1).trans deg)
  rw [Fin.prod_univ_two]
  simp only [Polynomial.coe_evalRingHom,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
    Polynomial.eval_X,invPair,Matrix.cons_val_zero,Matrix.cons_val_one,inv_pow]
  apply mul_right_cancel₀ (pow_ne_zero (m 1) nx)
  simp only [mul_assoc,inv_mul_cancel₀ (pow_ne_zero (m 1) nx),mul_one]
  rw [←pow_add,Nat.sub_add_cancel (show m 1 ≤ m 0+D by omega),pow_add]
  ring

private theorem torusFiniteLevels (P : Poly k 2) (varying : ¬∃ s : k,∀ x∈torus k,eval x P=s) (s : k) :
    {x | x∈torus k ∧ eval x P=s}.Finite := by
  let d := P.totalDegree
  let Q := torusNumerator P d-Polynomial.C s*Polynomial.X^d
  have value (x : k) (nz : x≠0) : Q.eval x=x^d*(eval (invPair x) P-s) := by
    simp only [Q,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
      Polynomial.eval_X,torusNumerator_eval P d le_rfl nz]
    ring
  have nonzero : Q≠0 := by
    intro z
    apply varying
    use s
    intro x hx
    obtain ⟨nz,coord⟩ := torus_coord hx
    have eq := value (x 0) nz
    rw [z,Polynomial.eval_zero,←coord,zero_eq_mul] at eq
    exact sub_eq_zero.mp (eq.resolve_left (pow_ne_zero _ nz))
  apply (Q.roots.toFinset.finite_toSet.image (invPair (k:=k))).subset
  rintro x ⟨hx,val⟩
  obtain ⟨nz,coord⟩ := torus_coord hx
  refine ⟨x 0,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nonzero).mpr ?_),coord.symm⟩
  rw [Polynomial.IsRoot,value _ nz,←coord,val,sub_self,mul_zero]

private def torusSquare (P : Poly k 2) : Poly k 2 :=
  eval₂Hom C (fun i ↦ X i^2) P

private theorem torusSquare_eval {K : Type} [Field K] (φ : k →+* K) (P : Poly k 2) (x : Vec K 2) :
    eval x (map φ (torusSquare P))=eval (fun i ↦ (x i)^2) (map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [torusSquare]
  | add P Q hP hQ =>
    simpa only [torusSquare,map_add] using congrArg₂ (·+·) hP hQ
  | mul_X P i hP =>
    simpa only [torusSquare,map_mul,map_pow,eval₂Hom_X',map_X,eval_X] using congrArg (·*(x i)^2) hP

private theorem torusTrace [Fintype k] (ψ : AddChar k ℂ) (P : Poly k 2) :
    extensionSum (polynomialPhase (torus (Alg k)) P) (Algebra.ofId k (Alg k)) ψ 0 =
      ∑ x : k,if x=0 then 0 else ψ (eval (invPair x) P) := by
  rw [polynomialPhase_ground_sum,←(finTwoArrowEquiv k).symm.sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  change (∑ y : k,if geomGrid (torus (Alg k)) ![x,y] then ψ (eval ![x,y] P) else 0)=_
  have mask (y : k) : geomGrid (torus (Alg k)) ![x,y] ↔ x*y=1 := by
    change algebraMap k (Alg k) x * algebraMap k (Alg k) y=1 ↔ _
    rw [←map_mul,←map_one (algebraMap k (Alg k))]
    exact (algebraMap k (Alg k)).injective.eq_iff
  simp_rw [mask]
  by_cases z : x=0
  · simp [z]
  · have cond (y : k) : x*y=1 ↔ y=x⁻¹ := ⟨eq_inv_of_mul_eq_one_right,fun h ↦ h ▸ mul_inv_cancel₀ z⟩
    simp_rw [cond]
    simp [z,invPair]

theorem oddTorusPolynomialWeil (D : ℕ) :
    ∃ (C₀ : ℝ) (p₀ : ℕ),0<C₀ ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (P : Poly k 2),P.totalDegree≤D →
      ‖∑ x : k,(quadraticChar k x:ℂ)*ψ (eval ![x,x⁻¹] P)‖≤C₀*Real.sqrt (residueSize k) := by
  obtain ⟨A,p,ap,bound⟩ := planeCurveFinitePhase_bound 5 (2*D)
  refine ⟨2*A,max p 2,by positivity,?_⟩
  intro k _ _ high ψ nt P deg
  change ‖∑ x : k,(quadraticChar k x:ℂ)*ψ (eval (invPair x) P)‖≤2*A*Real.sqrt (residueSize k)
  let K := Alg k
  let η := algebraMap k K
  have odd : ringChar k≠2 := by omega
  have char := (le_max_left ..).trans_lt high
  obtain ⟨cx,small⟩ := torusGeometry K
  have defined (Q : Poly k 2) : (polynomialPhase (torus K) Q).definedOver := by
    apply polynomialPhase_definedOver
    intro τ x
    change τ (x 0)*τ (x 1)=1 ↔ x 0*x 1=1
    rw [←map_mul]
    exact (show τ (x 0*x 1)=1 ↔ τ (x 0*x 1)=τ 1 from by rw [map_one]).trans τ.injective.eq_iff
  let g (x : k) : ℂ := if x=0 then 0 else ψ (eval (invPair x) P)
  have square : (∑ x : k,g (x^2))=∑ x : k,((quadraticChar k x:ℂ)+1)*g x := by
    calc
      _ = ∑ y : k,∑ x : k,if x^2=y then g y else 0 := by rw [sum_comm];simp
      _ = _ := by
        apply sum_congr rfl
        intro y _
        have card : ((univ.filter (fun x : k ↦ x^2=y)).card : ℤ)=quadraticChar k y+1 := by
          simpa only [Set.toFinset_ofPred] using quadraticChar_card_sqrts odd y
        rw [←sum_filter,sum_const,nsmul_eq_mul]
        exact congrArg (·*g y) (by exact_mod_cast card)
  have formula : (∑ x : k,(quadraticChar k x:ℂ)*ψ (eval (invPair x) P))=(∑ x : k,g (x^2))-(∑ x : k,g x) := by
    rw [square,←sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    by_cases z : x=0 <;> simp [g,z,add_mul]
  by_cases constant : ∃ c : K,∀ x∈torus K,eval x (geometric P)=c
  · obtain ⟨c,hc⟩ := constant
    have mapPair (x : k) : η ∘ invPair x=invPair (η x) := by
      funext i
      fin_cases i <;> simp [invPair,η]
    have val (x : k) (nz : x≠0) : eval (invPair x) P=eval (invPair (1:k)) P := by
      apply η.injective
      rw [MvPolynomial.map_eval,MvPolynomial.map_eval,mapPair,mapPair]
      have mem (y : k) (ny : y≠0) : invPair (η y)∈torus K := by
        change η y*(η y)⁻¹=1
        exact mul_inv_cancel₀ ((map_ne_zero η).mpr ny)
      exact (hc _ (mem x nz)).trans (hc _ (mem 1 one_ne_zero)).symm
    have eq (x : k) : (quadraticChar k x:ℂ)*ψ (eval (invPair x) P)=
        (quadraticChar k x:ℂ)*ψ (eval (invPair (1:k)) P) := by
      by_cases z : x=0 <;> simp [z,val]
    simp_rw [eq,←sum_mul]
    have z : (∑ x : k,(quadraticChar k x:ℂ))=0 := by exact_mod_cast quadraticChar_sum_zero odd
    rw [z,zero_mul,norm_zero]
    positivity
  · have copied : ¬∃ c : K,∀ x∈torus K,eval x (geometric (torusSquare P))=c := by
      rintro ⟨c,eq⟩
      apply constant
      refine ⟨c,fun x hx ↦ ?_⟩
      obtain ⟨nz,coord⟩ := torus_coord hx
      obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (x 0) (by decide : 0<2)
      have unz : u≠0 := fun z ↦ nz (by simpa [z] using hu.symm)
      have inside : invPair u∈torus K := mul_inv_cancel₀ unz
      have val := eq _ inside
      rw [show geometric (torusSquare P)=map η (torusSquare P) from rfl,torusSquare_eval] at val
      have same : (fun i ↦ (invPair u i)^2)=x := by
        funext i
        rw [coord]
        fin_cases i <;> simp [invPair,hu,inv_pow]
      exact same ▸ val
    have P₂ : (torusSquare P).totalDegree≤2*D := by
      have d₂ := totalDegree_eval₂_C_comp_le (D:=2) P (RingHom.id k) (f:=fun i ↦ (X i : Poly k 2)^2)
        (fun i _ ↦ (totalDegree_pow (X i : Poly k 2) 2).trans (by simp))
      simpa [torusSquare,Nat.mul_comm] using d₂.trans (Nat.mul_le_mul_right 2 deg)
    have first := bound k char _ P cx (by omega) (defined P) small (torusFiniteLevels _ constant) ψ nt
    have second := bound k char _ (torusSquare P) cx P₂ (defined _) small (torusFiniteLevels _ copied) ψ nt
    rw [torusTrace] at first second
    have same (x : k) : eval (invPair x) (torusSquare P)=eval (invPair (x^2)) P := by
      have v := torusSquare_eval (RingHom.id k) P (invPair x)
      have eq : (fun i ↦ (invPair x i)^2)=invPair (x^2) := by
        funext i
        fin_cases i <;> simp [invPair,inv_pow]
      simpa only [map_id,eq] using v
    have tests (x : k) : (if x=0 then 0 else ψ (eval (invPair x) (torusSquare P)))=g (x^2) := by
      by_cases z : x=0 <;> simp [g,z,same]
    simp_rw [tests] at second
    rw [formula]
    exact (norm_sub_le ..).trans ((add_le_add second first).trans_eq (by ring))

end DimensionGrowth.RegularPencil
