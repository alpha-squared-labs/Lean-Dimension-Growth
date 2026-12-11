/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroRankOneParametrization
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreSplitRow
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The cubic identity and the ratio equation place the entire original
frequency in a two-parameter polynomial family over the displacement.
Two compatible top scalars reduce that family to a single direction. -/

@[expose] public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {N : ℕ}

/-- Multiplication by b maps binary linear forms injectively into binary
cubics. A linear retraction recovers the two tail frequencies from the
zero-cubic equation, including when the cubic restriction is not divisible by b. -/
theorem quadricConic_top_tail (F : Poly k (N+3)) (b : Poly k 2) (nb : b≠0) :
    ∃ L : Vec k 2, ∀ (h w : Vec k (N+3)) (u μ : k), quadricConicExceptional F b h w u μ →
      Fin.tail (back (m:=N) w)+u • Fin.tail (back (m:=N) (gradientAt F h))=(-u*μ) • L := by
  let J := Fintype.linearCombination k (fun i : Fin 2 ↦ X i*b)
  have effect (v : Vec k 2) : J v=linForm v*b := by
    simp only [J,Fintype.linearCombination_apply,linForm,smul_eq_C_mul,Finset.sum_mul,mul_assoc]
  have inj : Function.Injective J := by
    intro v t eq
    rw [effect,effect] at eq
    have e := mul_right_cancel₀ nb eq
    funext i
    simpa [pderiv_linForm] using congrArg (fun P : Poly k 2 ↦ (pderiv i P).coeff 0) e
  obtain ⟨r,inv⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have left (a : Vec k 2) : r (J a)=a := DFunLike.congr_fun inv a
  let f := linearPullback (quadricConicDirectionMap k N) F
  refine ⟨r f,?_⟩
  intro h w u μ top
  let z := Fin.tail (back (m:=N) w)
  let g := Fin.tail (back (m:=N) (gradientAt F h))
  have eq : (u*μ) • f+(J z+u • J g)=0 := by
    simpa only [effect,smul_eq_C_mul,add_mul,mul_assoc,quadricConicTopCubic,f,z,g] using top.1
  have applied := congrArg r eq
  simp only [map_add,map_zero,map_smul,left] at applied
  rw [neg_mul,neg_smul]
  exact eq_neg_of_add_eq_zero_left ((add_comm ..).trans applied)

def quadricConicTwistPolynomials (F : Poly k (N+3)) (M : Mat k N) (B : Fin N → Poly k 3) :
    Fin (N+3) → Poly k (N+3) :=
  Fin.append (quadricZeroCentreShiftPolynomials M B)
    (Fin.cons (C 2*F) (fun i : Fin 2 ↦ pderiv (i.succ.natAdd N) F))

theorem quadricConic_twistPolynomials_degree (F : Poly k (N+3)) (cubic : F.IsHomogeneous 3)
    (M : Mat k N) (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2) (i : Fin (N+3)) :
    (quadricConicTwistPolynomials F M B i).totalDegree ≤ 3 := by
  cases i using Fin.addCases with
  | left i =>
    rw [quadricConicTwistPolynomials,Fin.append_left]
    exact (quadricZeroCentre_shiftPolynomials_homogeneous M B hom i).totalDegree_le.trans (by decide : 2≤3)
  | right i =>
    cases i using Fin.cases with
    | zero =>
      rw [quadricConicTwistPolynomials,Fin.append_right,Fin.cons_zero]
      exact (cubic.C_mul 2).totalDegree_le
    | succ i =>
      rw [quadricConicTwistPolynomials,Fin.append_right,Fin.cons_succ]
      exact (show (pderiv (i.succ.natAdd N) F).IsHomogeneous 2 from cubic.pderiv).totalDegree_le.trans (by decide : 2≤3)

/-- The same two coefficient vectors work at all scalars and all original
displacements and frequencies. Their displacement degrees are at most
three. The constant vector is independent of the field elements u and μ. -/
theorem quadricConic_top_frequency_model (F : Poly k (N+3)) (b : Poly k 2) (nb : b≠0)
    (M : Mat k N) (B : Fin N → Poly k 3) (w₀ : Vec k N) :
    ∃ E : Vec k (N+3), ∀ (h w : Vec k (N+3)) (u μ : k),
      front (m:=N) w + u • quadricZeroCentreShift M B (front h) (back h)=(-u*μ) • w₀ →
      quadricConicExceptional F b h w u μ →
      quadricConicFrequency ((0:Fin 3).natAdd N) h w =
        (-u) • (fun i ↦ eval h (quadricConicTwistPolynomials F M B i)) + (-u*μ) • E := by
  obtain ⟨L,tail⟩ := quadricConic_top_tail F b nb
  let E := Fin.append w₀ (Fin.cons 0 L)
  refine ⟨E,?_⟩
  intro h w u μ out top
  have val (i : Fin N) : eval h (quadricZeroCentreShiftPolynomials M B i)=
      quadricZeroCentreShift M B (front h) (back h) i := by
    have e := quadricZeroCentre_shiftPolynomials_eval M B (front h) (back h) i
    rwa [show Fin.append (front (m:=N) h) (back (m:=N) h)=h from Fin.append_castAdd_natAdd] at e
  funext i
  cases i using Fin.addCases with
  | left i =>
    have eq := congrFun out i
    change (front (m:=N) w) i+u*quadricZeroCentreShift M B (front h) (back h) i=(-u*μ)*w₀ i at eq
    have ne : i.castAdd 3≠(0:Fin 3).natAdd N := by
      intro eq'
      have impossible := congrArg Fin.val eq'
      simp only [Fin.val_castAdd,Fin.val_natAdd,Fin.val_zero,Nat.add_zero] at impossible
      omega
    simp only [quadricConicFrequency,Function.update_of_ne ne,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,quadricConicTwistPolynomials,Fin.append_left,E,val,neg_mul]
    change (front (m:=N) w) i=_
    linear_combination eq
  | right i =>
    cases i using Fin.cases with
    | zero =>
      simp only [quadricConicFrequency,Function.update_self,Pi.add_apply,Pi.smul_apply,smul_eq_mul,E,
        quadricConicTwistPolynomials,Fin.append_right,Fin.cons_zero,map_mul,eval_C,mul_zero,add_zero]
      linear_combination top.2
    | succ i =>
      have eq := congrFun (tail h w u μ top) i
      change w (i.succ.natAdd N)+u*eval h (pderiv (i.succ.natAdd N) F)=(-u*μ)*L i at eq
      have ne : i.succ.natAdd N≠(0:Fin 3).natAdd N := by simp
      simp only [quadricConicFrequency,Function.update_of_ne ne,Pi.add_apply,Pi.smul_apply,smul_eq_mul,E,
        quadricConicTwistPolynomials,Fin.append_right,Fin.cons_succ]
      linear_combination eq

/-- Two different scalars in the same affine span force the frequency
itself onto the constant line, by eliminating their common varying direction. -/
theorem quadricConic_two_frequency_model {n : ℕ} (w A E : Vec k n) {u t s r : k} (ne : u≠t)
    (hu : w=(-u) • A+s • E) (ht : w=(-t) • A+r • E) : ∃ c : k, w=c • E := by
  refine ⟨(t*s-u*r)/(t-u),funext fun i ↦ ?_⟩
  have one := congrFun hu i
  have two := congrFun ht i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at one two ⊢
  field_simp [sub_ne_zero.mpr ne.symm]
  linear_combination t*one-u*two

end DimensionGrowth
