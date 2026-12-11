/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilRegularCentre
import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldQuadricCount
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicParameters
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularRootLines
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! Removing the two translated endpoint determinants costs at most
twice the pencil width times the field size on the original normal plane. -/
public noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.Pencil
open ZeroCentre (regularMember)
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] {m : ℕ}

theorem endpointPlaneDeletion (P : Pencil k m) (reg : P.regular) (p : Vec k 2) (r : k)
    (g : Vec k 2 → ℂ) (A : ℝ) (nn : 0≤A) (amp : ∀ t, ‖g t‖≤A) :
    ‖(∑ t : Vec k 2,if rayEndpointPair P p r t then g t else 0)-∑ t,g t‖≤
      (2*m:ℕ)*residueSize k*A := by
  let D := (pencilPolynomial P).det
  let T (z : Vec k 2) := affineTranslate z D
  have value (x z : Vec k 2) : eval x (T z)=(P.matrix (x+z)).det :=
    (affineTranslate_eval ..).trans (SixRegular.memberDeterminant_eval ..)
  have nonzero (z : Vec k 2) : T z≠0 := by
    obtain ⟨u,unit⟩ := reg
    intro zero
    apply unit
    simpa only [zero,map_zero,sub_add_cancel] using (value (u-z) z).symm
  let M := T (-(r • p)) * T ((1-r) • p)
  have nz : M≠0 := mul_ne_zero (nonzero _) (nonzero _)
  have mon : M.totalDegree ≤ m+m := (totalDegree_mul ..).trans (Nat.add_le_add
    ((affineTranslate_degree ..).le.trans (SixRegular.memberDeterminant_homogeneous P).totalDegree_le)
    ((affineTranslate_degree ..).le.trans (SixRegular.memberDeterminant_homogeneous P).totalDegree_le))
  let Bad := univ.filter (fun x : Vec k 2 ↦ ¬rayEndpointPair P p r x)
  have read : (Bad : Set _)={x | eval x M=0} := by
    ext x
    simp only [Bad,mem_coe,mem_filter,mem_univ,true_and,Set.mem_ofPred_eq,M,map_mul,value,
      rayEndpointPair,ZeroCentre.regularMember,sub_eq_add_neg]
    exact not_and_or.trans ((or_congr not_not not_not).trans mul_eq_zero.symm)
  have cap : Bad.card≤(2*m)*Fintype.card k := by
    have c := finiteFieldPolynomial_zeroCard (n:=1) M nz
    rw [←read,Set.ncard_coe_finset,pow_one] at c
    simpa [two_mul] using c.trans (Nat.mul_le_mul_right (Fintype.card k) mon)
  rw [←sum_sub_distrib]
  calc
    _ ≤ ∑ t : Vec k 2, if ¬rayEndpointPair P p r t then A else 0 := by
      apply (norm_sum_le ..).trans (sum_le_sum _)
      intro t _
      by_cases ok : rayEndpointPair P p r t <;> simp [ok,amp]
    _ = (Bad.card:ℝ)*A := by rw [←sum_filter,sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold residueSize; exact_mod_cast cap) nn

/-- Decompose the original normal plane into its q finite slopes and the
vertical direction. A common bound on punctured ray sums costs q+1. -/
theorem originalPlaneRay_bound (g : Vec k 2 → ℂ) (zero : g 0=0) (A : ℝ)
    (ray : ∀ q : Vec k 2, ‖∑ t : k, if t=0 then 0 else g (t • q)‖≤A) :
    ‖∑ x,g x‖≤(residueSize k+1)*A := by
  let z : Vec k 2 := ![0,1]
  let J (v : k) : Vec k 2 := ![1,v]
  let R (v : Vec k 2) := ∑ t : k,if t=0 then 0 else g (t • v)
  have total : (∑ x,g x)=R z+∑ v : k,R (J v) := by
    rw [←(finTwoArrowEquiv k).symm.sum_comp,Fintype.sum_prod_type]
    change (∑ a:k,∑ b:k,g ![a,b])=_
    have vert : (∑ b:k,g ![0,b])=R z := by
      apply sum_congr rfl
      intro b _
      by_cases bz : b=0
      · subst b
        rw [show (![0,0] : Vec k 2)=0 from by ext i; fin_cases i <;> rfl]
        simpa only [ite_true] using zero
      · rw [ite_eq_right bz]
        apply congrArg g
        ext i
        fin_cases i <;> simp [z]
    have horiz (a : k) (nz : a≠0) : (∑ b:k,g ![a,b])=∑ v:k,g (a • J v) := by
      rw [←Equiv.sum_comp (Equiv.mulLeft₀ a nz) (fun b:k ↦ g ![a,b])]
      apply sum_congr rfl
      intro v _
      apply congrArg g
      ext i
      fin_cases i <;> simp [J]
    have expand (a : k) : (∑ b:k,g ![a,b])=
        (if a=0 then R z else 0)+∑ v:k,if a=0 then 0 else g (a • J v) := by
      by_cases nz : a=0
      · simpa [nz] using vert
      · simpa [nz] using horiz a nz
    simp_rw [expand]
    rw [sum_add_distrib,sum_comm (f:=fun a v:k ↦ if a=0 then 0 else g (a • J v))]
    simp [R]
  rw [total]
  apply (norm_add_le ..).trans
  have h := (norm_sum_le (f:=fun v ↦ R (J v)) univ).trans (sum_le_sum (fun v _ ↦ ray (J v)))
  calc
    _ ≤ A+(∑ _v:k,A) := add_le_add (ray z) h
    _ = _ := by simp [residueSize,add_mul,add_comm]

end DimensionGrowth.Pencil
