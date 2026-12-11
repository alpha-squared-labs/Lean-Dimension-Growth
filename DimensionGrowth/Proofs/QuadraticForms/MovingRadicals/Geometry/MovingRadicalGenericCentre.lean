/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalCommonCentres
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilRegularCentre
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen

/-! For each scalar pair, integrate a rank-r tangential Gaussian at the
actual retained centre and enforce common-radical compatibility. The endpoint
mask is independent of the choice of centres. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil RegularRadical
variable {k : Type} [Field k] [Fintype k] {N m : ℕ}

@[expose] def genericPart (ψ : AddChar k ℂ) (F : Poly k (N+2)) (mask keep : Vec k 2 → Prop) (h w : Vec k (N+2)) :=
  scalarPiece ψ F {x | mask (back (m:=N) (n:=2) x)} (fun h x a b ↦
    a*b*(a+b)≠0 ∧ keep (back (m:=N) (n:=2) (x+(b/(a+b)) • h))) h w

private theorem tangentPlane (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (P : Pencil k N) {F : Poly k (N+2)}
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (keep : Vec k 2 → Prop) (rank : ∀ t,keep t → (P.matrix t).rank=m) {σ : k} (nz : σ≠0)
    (v : Vec k N) (l : Vec k 2) (first second : Vec k 2 → Prop) :
    ‖∑ t : Vec k 2,if keep t ∧ first t ∧ second t then rayTangentSum ψ F t σ 1 v l else 0‖ ≤
      ((commonCentres P keep σ v).card:ℝ)*residueSize k^((N:ℝ)-m/2) := by
  let weight (t : Vec k 2) := if keep t ∧ first t ∧ second t then rayTangentSum ψ F t σ 1 v l else 0
  let T := commonCentres P keep σ v
  have off (t : Vec k 2) (ht : t∉T) : weight t=0 := by
    by_cases on : keep t ∧ first t ∧ second t
    swap
    · exact ite_eq_right on
    simp only [weight,ite_eq_left on]
    have bad : ¬∀ a∈P.commonRadical,σ*eval t (radicalOutput P a)+dot v a=0 :=
      fun ok ↦ ht (mem_filter.mpr ⟨mem_univ _,on.1,ok⟩)
    push Not at bad
    obtain ⟨a,ha,live⟩ := bad
    have ka : a∈(P.matrix t).mulVecLin.ker := (iInf_le (fun q : Vec k 2 ↦ (P.matrix q).mulVecLin.ker) t) ha
    apply rayTangent_offRadical ψ nt odd P model t σ 1 v l
    refine ⟨a,ka,?_⟩
    change (((σ*1^2) • (fun i ↦ eval t (P.b i))+v) ⬝ᵥ a)≠0
    rw [one_pow,mul_one,add_dotProduct,smul_dotProduct,smul_eq_mul]
    rwa [RegularRadical.output_eval] at live
  change ‖∑ t,weight t‖≤_
  rw [←sum_subset (subset_univ T) (fun t _ h ↦ off t h)]
  apply (norm_sum_le ..).trans
  have per (t) (_ : t∈T) : ‖weight t‖≤residueSize k^((N:ℝ)-m/2) := by
    by_cases on : keep t ∧ first t ∧ second t
    · simpa only [weight,ite_eq_left on,rank t on.1] using
        rayTangent_norm_le ψ nt odd P model t (by simpa using nz : σ*1≠0) v l
    · simpa only [weight,ite_eq_right on,norm_zero] using
        Real.rpow_nonneg (show 0≤residueSize k from Nat.cast_nonneg _) ((N:ℝ)-m/2)
  exact (sum_le_sum per).trans_eq (by simp [T,nsmul_eq_mul])

theorem genericCentre_bound [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) {F : Poly k (N+2)} (hom : F.IsHomogeneous 3) (P : Pencil k N)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (mask keep : Vec k 2 → Prop) (rank : ∀ t,keep t → (P.matrix t).rank=m) (D : ℝ) (nonneg : 0≤D)
    (cap : ∀ σ : k,σ≠0 → ∀ v : Vec k N,((commonCentres P keep σ v).card:ℝ)≤D)
    (h w : Vec k (N+2)) : ‖genericPart ψ F mask keep h w‖≤D*residueSize k^((N:ℝ)-m/2) := by
  let Q := residueSize k
  let bound := D*Q^((N:ℝ)-m/2)
  have pos : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  let S := {x : Vec k (N+2) | mask (back (m:=N) (n:=2) x)}
  let slice (a b : k) := phaseSum ψ {x | appendMask S h x ∧ a*b*(a+b)≠0 ∧
    keep (back (m:=N) (x+(b/(a+b)) • h))} (fun x ↦ a*eval x F+b*eval (x+h) F+dot w x)
  have each (a b : k) : ‖slice a b‖≤bound := by
    by_cases live : a*b*(a+b)≠0
    swap
    · simpa only [slice,phaseSum,Set.mem_ofPred_eq,live,false_and,and_false,ite_false,sum_const_zero,norm_zero] using
        mul_nonneg nonneg (Real.rpow_nonneg pos.le ((N:ℝ)-m/2))
    have den := (mul_ne_zero_iff.mp live).2
    dsimp only [slice,S]
    rw [Set.ext (a:={x | appendMask {y : Vec k (N+2) | mask (back (m:=N) (n:=2) y)} h x ∧ a*b*(a+b)≠0 ∧
          keep (back (m:=N) (x+(b/(a+b)) • h))})
        (b:={x | appendMask {y : Vec k (N+2) | mask (back (m:=N) (n:=2) y)} h x ∧ keep (back (m:=N) (x+(b/(a+b)) • h))})
        (fun _ ↦ ⟨fun ⟨s,_,t⟩ ↦ ⟨s,t⟩,fun ⟨s,t⟩ ↦ ⟨s,live,t⟩⟩),
      normalCentre_fixedPair ψ hom mask keep h w a b den,
      norm_mul,AddChar.norm_apply,one_mul]
    exact (tangentPlane ψ nt odd P model keep rank den _ _ _ _).trans
      (mul_le_mul_of_nonneg_right (cap _ den _) (Real.rpow_nonneg pos.le _))
  change ‖(Fintype.card k:ℂ)⁻¹^2 * ∑ a : k,∑ b : k,slice a b‖≤bound
  rw [norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans
    (sum_le_sum fun a _ ↦ (norm_sum_le ..).trans (sum_le_sum fun b _ ↦ each a b))) (sq_nonneg _)).trans_eq
  simp only [sum_const,card_univ,nsmul_eq_mul]
  change Q⁻¹^2*(Q*(Q*bound))=bound
  field_simp

end DimensionGrowth.MovingRadical
