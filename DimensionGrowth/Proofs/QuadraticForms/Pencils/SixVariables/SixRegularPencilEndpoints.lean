/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularPencilCentre
import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldQuadricCount
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! The two translated determinant masks in the six-variable regular-pencil count cost at most
twelve times the fourth power of the residue-field size in the
normalized sum over the original scalar pairs. -/
@[expose] public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.SixRegularPencil
variable {k : Type} [Field k] [Fintype k]

/-- Each translate of the bad normal directions has at most 6q points. -/
theorem badNormal_card (P : Pencil k 6) (reg : P.regular) (h : Vec k 2) :
    {t : Vec k 2 | ¬regularAt P (t+h)}.ncard≤6*Fintype.card k := by
  let D := (pencilPolynomial P).det
  have val (t : Vec k 2) : eval t D=(P.matrix t).det := by
    rw [show D=(pencilPolynomial P).det from rfl,RingHom.map_det,Pencil.eval_matrix]
  have nz : D≠0 := by
    obtain ⟨s,hs⟩ := reg
    exact fun z ↦ hs (by rw [←val,z,map_zero])
  let B := {z : Vec k 2 | eval z D=0}
  let e := Equiv.addRight h
  have eq : {t : Vec k 2 | ¬regularAt P (t+h)}=e ⁻¹' B := by
    ext t; simp [B,e,regularAt,val]
  rw [eq,Set.ncard_preimage_of_injective_subset_range e.injective (by simp [e.surjective.range_eq])]
  have count := finiteFieldPolynomial_zeroCard (n:=1) D nz
  have deg := (Pencil.graphDegrees k P 0 0).1
  exact (show B.ncard≤D.totalDegree*Fintype.card k by simpa only [pow_one] using count).trans
    (Nat.mul_le_mul_right _ deg)

theorem badEndpoints_card (P : Pencil k 6) (reg : P.regular) (p : Vec k 2) (ρ : k) :
    {t : Vec k 2 | ¬endpointPair P p ρ t}.ncard≤12*Fintype.card k := by
  let A := {t : Vec k 2 | ¬regularAt P (t+ -(ρ • p))}
  let B := {t : Vec k 2 | ¬regularAt P (t+(1-ρ) • p)}
  have eq : {t : Vec k 2 | ¬endpointPair P p ρ t}=A ∪ B := by
    ext t
    change ¬(_ ∧ _) ↔ _ ∨ _
    simpa only [A,B,Set.mem_ofPred_eq,sub_eq_add_neg] using (not_and_or : ¬(regularAt P (t-ρ • p) ∧ regularAt P (t+(1-ρ) • p)) ↔ _)
  rw [eq]
  have cap := (Set.ncard_union_le A B).trans (Nat.add_le_add (badNormal_card P reg _) (badNormal_card P reg _))
  omega

def openPair (ψ : AddChar k ℂ) (F : Poly k (6+2)) (P : Pencil k 6) (h w : Vec k (6+2)) (σ ρ : k) : ℂ :=
  let U := σ*ρ*(1-ρ)
  let f := w+U • gradientAt F h
  ψ (U*(1-2*ρ)*eval h F-ρ*dot w h)*∑ t : Vec k 2,if regularAt P t then
    completed ψ P σ (front f) (back (m:=6) f) t else 0

theorem endpoint_error [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    {F : Poly k (6+2)} (hom : F.IsHomogeneous 3) (P : Pencil k 6) (reg : P.regular)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (h w : Vec k (6+2)) (σ ρ : k) (ns : σ≠0) :
    ‖openPair ψ F P h w σ ρ-regularPair ψ F P h w σ ρ‖≤12*residueSize k^4 := by
  let U := σ*ρ*(1-ρ)
  let f := w+U • gradientAt F h
  let p := back (m:=6) h
  let term := completed ψ P σ (front f) (back (m:=6) f)
  let q := residueSize k
  let S := Finset.univ.filter fun t : Vec k 2 ↦ ¬endpointPair P p ρ t
  have cap : S.card≤12*Fintype.card k := by
    have eq : (S : Set (Vec k 2))={t | ¬endpointPair P p ρ t} := by ext; simp [S]
    simpa only [←eq,Set.ncard_coe_finset] using badEndpoints_card P reg p ρ
  have each (t) : ‖(if regularAt P t then term t else 0)-
      (if regularAt P t ∧ endpointPair P p ρ t then term t else 0)‖≤
      if ¬endpointPair P p ρ t then q^3 else 0 := by
    by_cases m : endpointPair P p ρ t
    · simp [m]
    by_cases r : regularAt P t
    · simp [m,r,term,completed,gauss_norm ψ nt odd P r,q]
    · simp [m,r,q,residueSize]
  rw [openPair,regularPair_formula ψ nt odd hom P model h w σ ρ ns,←mul_sub,norm_mul,AddChar.norm_apply,one_mul,
    ←Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  refine (Finset.sum_le_sum fun t _ ↦ each t).trans ?_
  rw [←Finset.sum_filter]
  change (∑ _t ∈ S,q^3)≤12*q^4
  rw [Finset.sum_const,nsmul_eq_mul]
  calc
    _ ≤ (12*q)*q^3 := mul_le_mul_of_nonneg_right (by change (S.card:ℝ)≤12*(Fintype.card k:ℝ); exact_mod_cast cap)
      (pow_nonneg (show 0≤q from Nat.cast_nonneg _) _)
    _ = _ := by ring

/-- The q⁻² two-scalar normalization pays for every scalar pair. -/
theorem endpoint_error_normalized [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) {F : Poly k (6+2)} (hom : F.IsHomogeneous 3) (P : Pencil k 6) (reg : P.regular)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (h w : Vec k (6+2)) (A : Finset (k × k)) (valid : ∀ a∈A,a.1≠0) :
    ‖(Fintype.card k:ℂ)⁻¹^2*A.sum (fun a : k × k ↦
      openPair ψ F P h w a.1 a.2-regularPair ψ F P h w a.1 a.2)‖≤12*residueSize k^4 := by
  let q := residueSize k
  have pos : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have cap : (A.card:ℝ)≤q^2 := by
    simpa only [q,residueSize,Fintype.card_prod,Nat.cast_mul,pow_two] using
      (Nat.cast_le (α:=ℝ)).mpr (Finset.card_le_univ A)
  rw [norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  change q⁻¹^2*_≤12*q^4
  apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (sq_nonneg _)).trans
  have bound := Finset.sum_le_sum (s:=A) fun a ha ↦ endpoint_error ψ nt odd hom P reg model h w a.1 a.2 (valid a ha)
  rw [Finset.sum_const,nsmul_eq_mul] at bound
  refine (mul_le_mul_of_nonneg_left (bound.trans (mul_le_mul_of_nonneg_right cap (by positivity))) (sq_nonneg _)).trans ?_
  change q⁻¹^2*(q^2*(12*q^4))≤12*q^4
  rw [←mul_assoc,←mul_pow,inv_mul_cancel₀ pos.ne',one_pow,one_mul]

end DimensionGrowth.SixRegularPencil
