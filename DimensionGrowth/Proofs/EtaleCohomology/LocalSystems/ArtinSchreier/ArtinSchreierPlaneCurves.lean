/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.FiniteFieldPlaneCurveCount
public import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldTranslateSums
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientProjectionHilbert
import TauCeti.FieldTheory.ArtinSchreier.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-! Geometric integrality of the Artin–Schreier plane covers used to
bound complete additive sums. A rational root over the rational
function field would be integral over the polynomial ring. A nonconstant
polynomial of the form w^p−w has degree divisible by p. -/

public noncomputable section
open MvPolynomial
open scoped Polynomial Classical
namespace DimensionGrowth

private theorem totalDegree_pow_exact {k : Type*} [Field k] {n : ℕ} (G : Poly k n)
    (nz : G ≠ 0) (e : ℕ) : (G^e).totalDegree = e*G.totalDegree := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ,totalDegree_mul_of_isDomain (pow_ne_zero e nz) nz,ih,Nat.succ_mul]

/-- Over any coefficient field of characteristic p, Y^p−Y=H is
irreducible if the positive degree of H is prime to p. This includes
geometric irreducibility after any extension of the coefficient field. -/
theorem artinSchreier_polynomialIrreducible {k : Type*} [Field k] (p : ℕ) (prime : p.Prime)
    [CharP k p] {n : ℕ} (H : Poly k n) (deg : ¬ p ∣ H.totalDegree) :
    Irreducible ((Polynomial.X^p-Polynomial.X-Polynomial.C H) : (Poly k n)[X]) := by
  let R := Poly k n
  let L := FractionRing R
  let f := algebraMap R L
  have inj : Function.Injective f := IsFractionRing.injective R L
  let _ : CharP L p := charP_of_injective_algebraMap inj p
  have monic : ((Polynomial.X^p-Polynomial.X-Polynomial.C H) : R[X]).Monic := by
    have high : ((Polynomial.X+Polynomial.C H) : R[X]).degree < ↑p := by
      rw [Polynomial.degree_X_add_C]; exact_mod_cast prime.one_lt
    convert Polynomial.monic_X_pow_sub high using 1
    ring
  apply (monic.irreducible_iff_irreducible_map_fraction_map (K:=L)).mpr
  simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]
  apply TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C
  intro w eq
  have integral : IsIntegral R w := ⟨Polynomial.X^p-Polynomial.X-Polynomial.C H,monic,by
    change Polynomial.eval₂ (algebraMap R L) w (Polynomial.X^p-Polynomial.X-Polynomial.C H)=0
    simp only [Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_C,eq,sub_self]⟩
  obtain ⟨g,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp integral
  have eqg : g^p-g=H := inj (by simpa only [map_sub,map_pow] using eq)
  have positive : 0 < H.totalDegree := Nat.pos_of_ne_zero (fun h ↦ deg (h ▸ dvd_zero p))
  by_cases d : g.totalDegree=0
  · have low := (totalDegree_sub (g^p) g).trans (max_le_max (totalDegree_pow g p) le_rfl)
    simp only [eqg,d,mul_zero,max_self,nonpos_iff_eq_zero] at low
    omega
  have ng : g ≠ 0 := fun h ↦ d (by simp [h])
  have grow : g.totalDegree < p*g.totalDegree := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right prime.one_lt (Nat.pos_of_ne_zero d)
  apply deg
  rw [←eqg,sub_eq_add_neg,totalDegree_add_eq_left_of_totalDegree_lt,
    totalDegree_pow_exact g ng]
  · exact dvd_mul_right .. 
  · change (-(g : Poly k n)).totalDegree < (g^p).totalDegree
    rw [totalDegree_neg,totalDegree_pow_exact g ng]
    exact grow

@[expose] def artinSchreierPlane {k : Type*} [Field k] (p : ℕ) (H : Poly k 1) : Poly k 2 :=
  X 0^p - X 0 - rename Fin.succ H

theorem artinSchreierPlane_geometric {k : Type} [Field k] (p : ℕ) (prime : p.Prime) [CharP k p]
    (H : Poly k 1) (deg : ¬ p ∣ H.totalDegree) : Irreducible (geometric (artinSchreierPlane p H)) := by
  let E := Alg k
  let ι := algebraMap k E
  have ir := artinSchreier_polynomialIrreducible p prime (map ι H)
    (by simpa only [totalDegree,support_map_of_injective _ ι.injective] using deg)
  apply (MulEquiv.irreducible_iff (finSuccEquiv E 1).toMulEquiv).mp
  change Irreducible (finSuccEquiv E 1 (geometric (artinSchreierPlane p H)))
  simpa only [geometric,artinSchreierPlane,map_sub,map_pow,map_X,map_rename,
    finSuccEquiv_X_zero,projectionTail_rename] using ir

theorem artinSchreierPlane_degree {k : Type} [Field k] (p : ℕ) (prime : p.Prime)
    (H : Poly k 1) (deg : ¬ p ∣ H.totalDegree) :
    (artinSchreierPlane p H).totalDegree=max p H.totalDegree := by
  have main : ((X 0 : Poly k 2)^p-X 0).totalDegree=p := by
    rw [sub_eq_add_neg,totalDegree_add_eq_left_of_totalDegree_lt,totalDegree_X_pow]
    simpa only [totalDegree_neg,totalDegree_X_pow,totalDegree_X] using prime.one_lt
  have tail : (rename Fin.succ H).totalDegree=H.totalDegree := by
    apply (totalDegree_rename_le ..).antisymm
    have lower := totalDegree_rename_le (fun _ : Fin 2 ↦ (0:Fin 1)) (rename Fin.succ H)
    rwa [rename_rename,show (fun _ : Fin 2 ↦ (0:Fin 1)) ∘ Fin.succ=id from Subsingleton.elim ..,
      rename_id_apply] at lower
  have diff : p≠H.totalDegree := fun eq ↦ deg (eq ▸ dvd_rfl)
  rcases lt_or_gt_of_ne diff with h | h
  · rw [artinSchreierPlane,sub_eq_add_neg,totalDegree_add_eq_right_of_totalDegree_lt,totalDegree_neg,tail,max_eq_right h.le]
    rwa [main,totalDegree_neg,tail]
  · rw [artinSchreierPlane,sub_eq_add_neg,totalDegree_add_eq_left_of_totalDegree_lt,main,max_eq_left h.le]
    rwa [main,totalDegree_neg,tail]

/-- One bound, uniform in the extension field and all coefficients, for
every additive translate of every univariate polynomial of fixed degree
prime to the fixed characteristic. -/
theorem artinSchreierPlane_translateCount (p d : ℕ) (prime : p.Prime) (nd : ¬p∣d) :
    ∃ C : ℝ, ∀ (k : Type) [Field k] [Fintype k], ringChar k=p →
      ∀ (F : Poly k 1), F.totalDegree=d → ∀ u t : k, u≠0 →
      ((Finset.univ.filter (fun w : k×k ↦ eval (fun _ ↦ w.2) F - u*(w.1^p-w.1)=t)).card:ℝ) ≤
        (Fintype.card k:ℝ)+C*Real.sqrt (Fintype.card k) := by
  obtain ⟨C,Q,_,one,points⟩ := finiteFieldHypersurfaceCount 1 (max p d) le_rfl
    (prime.two_le.trans (le_max_left ..))
  refine ⟨max C (Q^2),?_⟩
  intro k _ _ char F degree u t hu
  let q : ℝ := Fintype.card k
  let S := Finset.univ.filter (fun w : k×k ↦ eval (fun _ ↦ w.2) F-u*(w.1^p-w.1)=t)
  have qone : 1 ≤ q := by
    change (1:ℝ) ≤ (Fintype.card k : ℝ)
    exact_mod_cast (show 1 ≤ Fintype.card k from Fintype.card_pos)
  by_cases large : Q ≤ q
  · let _ : CharP k p := char ▸ ringChar.charP k
    let H := MvPolynomial.C u⁻¹ * (F-MvPolynomial.C t)
    have dpos : 0 < d := Nat.pos_of_ne_zero (fun h ↦ nd (h ▸ dvd_zero p))
    have subdeg : (F-MvPolynomial.C t).totalDegree=d := by
      rw [sub_eq_add_neg,totalDegree_add_eq_left_of_totalDegree_lt,degree]
      simpa only [totalDegree_neg,totalDegree_C,degree] using dpos
    have nz : F-MvPolynomial.C t ≠ 0 := fun h ↦ dpos.ne' (by simpa [h] using subdeg.symm)
    have dh : H.totalDegree = d := by
      dsimp only [H]
      rw [totalDegree_mul_of_isDomain (C_ne_zero.mpr (inv_ne_zero hu)) nz,totalDegree_C,zero_add,subdeg]
    have nh : ¬ p ∣ H.totalDegree := dh ▸ nd
    let G := artinSchreierPlane p H
    have count := (points k large G ((artinSchreierPlane_degree p prime H nh).trans (congrArg _ dh))
      (artinSchreierPlane_geometric p prime H nh)).2
    let emb (w : k×k) : Vec k 2 := ![w.1,w.2]
    have injective : Function.Injective emb := fun a b eq ↦ Prod.ext (congrFun eq 0) (congrFun eq 1)
    have tail (w : k×k) : emb w ∘ Fin.succ = (fun _ ↦ w.2) := by
      funext i; fin_cases i; rfl
    have maps : Set.MapsTo emb (S:Set _) {v : Vec k 2 | eval v G=0} := by
      intro w hw
      have h := (Finset.mem_filter.mp hw).2
      change eval (emb w) G=0
      simp only [G,artinSchreierPlane,map_sub,map_pow,eval_X,eval_rename,tail,H,map_mul,eval_C]
      change w.1^p-w.1-u⁻¹*(eval (fun _ ↦ w.2) F-t)=0
      field_simp
      linear_combination -h
    have size := Set.ncard_le_ncard_of_injOn emb maps injective.injOn (Set.toFinite _)
    rw [Set.ncard_coe_finset] at size
    change (S.card:ℝ) ≤ q+max C (Q^2)*Real.sqrt q
    apply ((Nat.cast_le (α:=ℝ).mpr size).trans count).trans
    simp only [pow_one,Nat.cast_one,show (1:ℝ)-1/2=1/2 by norm_num,←Real.sqrt_eq_rpow]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.sqrt_nonneg _))
  · have raw := Finset.card_le_univ S
    rw [Fintype.card_prod] at raw
    have top : q*q ≤ Q^2 := by
      rw [sq]
      exact mul_le_mul (le_of_not_ge large) (le_of_not_ge large) (by linarith) (by linarith)
    have grow := le_mul_of_one_le_right (sq_nonneg Q) (Real.one_le_sqrt.mpr qone)
    change (S.card:ℝ) ≤ q+max C (Q^2)*Real.sqrt q
    exact (show (S.card:ℝ) ≤ q*q by dsimp only [q]; exact_mod_cast raw).trans
      (top.trans (grow.trans ((mul_le_mul_of_nonneg_right (le_max_right C _) (Real.sqrt_nonneg _)).trans
        (le_add_of_nonneg_left (by linarith)))))

/-- A square-root estimate for all additive character sums of one-variable
polynomials of a fixed degree prime to the fixed characteristic. Its
constant is uniform over all finite fields of that characteristic. -/
theorem polynomialPhase_fixedCharacteristic (p d : ℕ) (prime : p.Prime) (nd : ¬p∣d) :
    ∃ C : ℝ, ∀ (k : Type) [Field k] [Fintype k], ringChar k=p →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ F : Poly k 1, F.totalDegree=d →
        ‖∑ x : k, ψ (eval (fun _ ↦ x) F)‖ ≤ C*Real.sqrt (residueSize k) := by
  obtain ⟨C,translate⟩ := artinSchreierPlane_translateCount p d prime nd
  refine ⟨C,?_⟩
  intro k _ _ char ψ nt F degree
  let _ : Fact p.Prime := ⟨prime⟩
  let _ : CharP k p := char ▸ ringChar.charP k
  let L := (frobenius k p).toAddMonoidHom-AddMonoidHom.id k
  have value (y : k) : L y=y^p-y := rfl
  obtain ⟨u,nu,kill⟩ := finiteField_annihilatingFrequency ψ nt L (by rw [value,one_pow,sub_self])
  have count := finiteField_translatePhase_bound ψ nt Finset.univ (fun x ↦ eval (fun _ ↦ x) F)
    (fun y ↦ u*(y^p-y)) kill (C*Real.sqrt (residueSize k)) (fun t ↦ by
      convert translate k char F degree u t nu using 1
      · apply congrArg (fun T : Finset (k×k) ↦ (T.card:ℝ))
        ext w
        simp
      · rfl)
  simpa only [Finset.card_univ,add_sub_cancel_left] using count

end DimensionGrowth
