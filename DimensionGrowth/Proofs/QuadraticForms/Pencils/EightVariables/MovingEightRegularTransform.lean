/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightRegularDirections
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointQuadraticBlock
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums

/-! The generic regular-centre contribution to the actual nonopposite
transform. Both translated endpoint tests are constant on each binary
quadratic block. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.MovingEightPair
variable {k : Type} [Field k] [Fintype k]

def regularTerm (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2)
    (H : Poly k 2) (h l : Vec k 8) (U ρ : k) (y : Vec k 5) : ℂ :=
  if eval (normal y) H ≠ 0 ∧ (P.matrix (normal y)).det ≠ 0 then centreTerm ψ F P b H h l U ρ y else 0

private theorem pencil_slice (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (F : Poly k 8) (P : Pencil k 2) (h l : Vec k 8) (U ρ : k) (u : Vec k 3)
    (ns : U/(ρ*(1-ρ)) ≠ 0) (det : (P.matrix (binary u)).det ≠ 0) :
    ‖∑ z : Vec k 2, ψ (phase F P h l U ρ (Fin.append u z))‖ ≤ residueSize k := by
  let σ := U/(ρ*(1-ρ))
  let t := binary u
  let f : Vec k 5 := back (m:=3) (l+U • gradientAt F h)
  let g := (fun i ↦ eval t (P.b i))
  let v := σ • g+back (m:=3) (n:=2) f
  let c := σ*eval t P.C + dot (front (n:=2) f) u + (U*eval h F-ρ*(2*U*eval h F+dot l h))
  have normalEq (z : Vec k 2) : normal (Fin.append u z)=t := rfl
  have tail (z : Vec k 2) : remainder P (Fin.append u z)=quad (P.matrix t) z + dot g z + eval t P.C := by
    have same : (![(Fin.append u z) 3,(Fin.append u z) 4] : Vec k 2)=z := by funext i; fin_cases i <;> rfl
    simp only [remainder,normalEq,same,g]
  have evalPhase (z : Vec k 2) : phase F P h l U ρ (Fin.append u z) =
      (σ*quad (P.matrix t) z + dot v z)+c := by
    rw [phase,tail,dot_append (s:=3) (b:=5),show dot (front (m:=3) (n:=5) (l+U • gradientAt F h)) 0=0 from dotProduct_zero _,zero_add]
    change σ*(_+_+_) + dot f (Fin.append u z)+_ = _
    rw [dot_append (s:=3) (b:=2)]
    change _ = (σ*_ + (σ • g+back f) ⬝ᵥ z) + c
    rw [add_dotProduct,smul_dotProduct]
    change _ = (σ*_+(σ*dot g z+dot (back f) z))+c
    dsimp only [c]
    ring
  simp_rw [evalPhase,AddChar.map_add_eq_mul,←Finset.sum_mul,norm_mul,AddChar.norm_apply,mul_one]
  have gauss := nonsingularScaledQuadratic_norm ψ nt odd (P.matrix t) ((P.sym₀.smul _).add (P.sym₁.smul _))
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det)) σ ns v
  simpa [phaseSum,AddChar.map_add_eq_mul] using gauss.le

private theorem regular_slice (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (h l : Vec k 8) (U ρ : k) (ns : U/(ρ*(1-ρ)) ≠ 0) (u : Vec k 3) :
    ‖∑ z : Vec k 2, regularTerm ψ F P b H h l U ρ (Fin.append u z)‖ ≤
      if regularPoint P b H (U/(ρ*(1-ρ))) (movedFrequency b H h l U) u then residueSize k else 0 := by
  let t := binary u
  let σ := U/(ρ*(1-ρ))
  let p : Vec k 5 := back (m:=3) h
  let v := front (n:=5) l
  let w := U • output b H p
  let O := output b H (Fin.append u (0 : Vec k 2))
  let keep := onOpen P H (Fin.append u (0 : Vec k 2)-ρ • p) ∧
    onOpen P H (Fin.append u (0 : Vec k 2)+(1-ρ) • p)
  have test (z : Vec k 2) :
      regularTerm ψ F P b H h l U ρ (Fin.append u z) =
        if regularPoint P b H σ (movedFrequency b H h l U) u ∧ keep then
          ψ (phase F P h l U ρ (Fin.append u z)) else 0 := by
    have root : compatible b H h l U ρ (Fin.append u z) ↔ σ • O = -(v+w) := by
      change σ • O+w= -v ↔ σ • O= -(v+w)
      constructor <;> intro eq <;> rw [eq_neg_iff_add_eq_zero] at eq ⊢ <;> abel_nf at eq ⊢ <;> exact eq
    have endpoints : (onOpen P H (Fin.append u z-ρ • p) ∧ onOpen P H (Fin.append u z+(1-ρ) • p)) ↔ keep := Iff.rfl
    change (if eval t H≠0 ∧ (P.matrix t).det≠0 then
        (if (onOpen P H (Fin.append u z-ρ • p) ∧ onOpen P H (Fin.append u z+(1-ρ) • p)) ∧
          compatible b H h l U ρ (Fin.append u z) then _ else 0) else 0) = _
    rw [if_congr (and_congr endpoints root) rfl rfl]
    have reg : regularPoint P b H σ (movedFrequency b H h l U) u ↔
        eval t H≠0 ∧ (P.matrix t).det≠0 ∧ σ • O= -(v+w) := Iff.rfl
    rw [if_congr (and_congr reg Iff.rfl) rfl rfl]
    have combine (A B C D : Prop) [Decidable A] [Decidable B] [Decidable C] [Decidable D] (s : ℂ) :
        (if A ∧ B then (if D ∧ C then s else 0) else 0) = (if (A ∧ B ∧ C) ∧ D then s else 0) := by
      by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> by_cases d : D <;> simp [*]
    exact combine _ _ _ _ _
  simp_rw [test]
  by_cases ok : regularPoint P b H σ (movedFrequency b H h l U) u
  · rw [ite_eq_left ok]
    by_cases on : keep
    · simp only [ite_eq_left (And.intro ok on)]
      exact pencil_slice ψ nt odd F P h l U ρ u ns ok.2.1
    · simp [on,residueSize]
  · rw [ite_eq_right ok]; simp [ok]

/-- Summation in the two pencil variables costs one factor of q for every
regular compatible triple, including the effect of both endpoint tests. -/
theorem regular_sum_le_card (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (h l : Vec k 8) (U ρ : k) (ns : U/(ρ*(1-ρ)) ≠ 0) :
    ‖∑ y : Vec k 5, regularTerm ψ F P b H h l U ρ y‖ ≤
      ({u : Vec k 3 | regularPoint P b H (U/(ρ*(1-ρ))) (movedFrequency b H h l U) u}.ncard:ℝ) * residueSize k := by
  classical
  rw [←(Fin.appendEquiv (α:=k) 3 2).sum_comp,Fintype.sum_prod_type]
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum fun u _ ↦ regular_slice ψ nt odd F P b H h l U ρ ns u).trans
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  simp only [←Set.ncard_coe_finset,Finset.coe_filter,Finset.mem_univ,true_and,le_refl]

/-- At each admissible scalar pair the regular part with nonzero direction
cubic costs at most six binary Gauss sums, with the original masks. -/
theorem regular_fixed_bound (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (hb : ∀ i, (b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2) (h l : Vec k 8)
    (U ρ : k) (nU : U ≠ 0) (r0 : ρ ≠ 0) (r1 : ρ ≠ 1)
    (nd : directionPolynomial b H (movedFrequency b H h l U) ≠ 0) :
    ‖∑ y : Vec k 5, regularTerm ψ F P b H h l U ρ y‖ ≤ 6*residueSize k := by
  classical
  let σ := U/(ρ*(1-ρ))
  have ns : σ≠0 := div_ne_zero nU (mul_ne_zero r0 (sub_ne_zero.mpr r1.symm))
  exact (regular_sum_le_card ψ nt odd F P b H h l U ρ ns).trans
    (mul_le_mul_of_nonneg_right (regularPoint_count P b H hb hH ns nd).2 (Nat.cast_nonneg _))

/-- Restoring q and summing every nonidentity regular-direction contribution
of the nonopposite transform gives at most 6q⁴ in eight effective variables. -/
theorem regular_nonidentity_bound (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (hb : ∀ i, (b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2) (h l : Vec k 8) :
    ‖(Fintype.card k : ℂ) * ∑ U ∈ Finset.univ.filter (fun u : k ↦ u ≠ 0 ∧
        directionPolynomial b H (movedFrequency b H h l u) ≠ 0),
      ∑ ρ ∈ quadricZeroCentreRatios k, ∑ y : Vec k 5, regularTerm ψ F P b H h l U ρ y‖ ≤
      6*residueSize k^4 := by
  classical
  let q := residueSize k
  have pos : 0 ≤ q := Nat.cast_nonneg _
  let us := Finset.univ.filter (fun u : k ↦ u ≠ 0 ∧ directionPolynomial b H (movedFrequency b H h l u) ≠ 0)
  have rows (U) (hU : U ∈ us) : ‖∑ ρ ∈ quadricZeroCentreRatios k, ∑ y : Vec k 5,
      regularTerm ψ F P b H h l U ρ y‖ ≤ q*(6*q) := by
    obtain ⟨nU,nd⟩ := (Finset.mem_filter.mp hU).2
    apply (norm_sum_le ..).trans
    apply (Finset.sum_le_sum (fun ρ hr ↦ regular_fixed_bound ψ nt odd F P b H hb hH h l U ρ nU
      (Finset.mem_filter.mp hr).2.1 (Finset.mem_filter.mp hr).2.2 nd)).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (by positivity)
  rw [norm_mul,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (Finset.sum_le_sum rows)) pos).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have cap : (us.card:ℝ) ≤ q := Nat.cast_le.mpr (Finset.card_le_univ _)
  calc
    _ ≤ q*(q*(q*(6*q))) := by gcongr
    _ = 6*q^4 := by ring

end DimensionGrowth.MovingEightPair
