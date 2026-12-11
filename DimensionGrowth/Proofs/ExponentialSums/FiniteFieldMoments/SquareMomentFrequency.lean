/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.SignedInverseMoment
public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SquareMomentBase
public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SquareMomentCubic

/-! At a single square output the endpoint mask is constant on the two
remaining summation variables. Their signed sums must stay together
until the common W-coordinate has been fixed. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

private def fill (x : Vec k 2) (w : k) : Vec k 3 := ![x 0,x 1,w]

omit [Field k] in
private theorem fill_snoc (x : Vec k 2) (w : k) : fill x w = Fin.snoc x w := by
  funext i; fin_cases i <;> rfl

private theorem fill_fourth (a b c : Vec k 2) (W u v : k) :
    fill a u + fill b (W-u) - fill c v = fill (a+b-c) (W-v) := by
  funext i
  fin_cases i <;> simp [fill]

private def squareMomentJoin : (SquareBaseTriple k × k × k × k) ≃ MomentTriple k where
  toFun p := (fill p.1.1 p.2.2.1,fill p.1.2.1 (p.2.1-p.2.2.1),fill p.1.2.2 p.2.2.2)
  invFun t := ((![t.1 0,t.1 1],![t.2.1 0,t.2.1 1],![t.2.2 0,t.2.2 1]),t.1 2+t.2.1 2,t.1 2,t.2.2 2)
  left_inv := by
    rintro ⟨⟨a,b,c⟩,W,u,v⟩
    have base (x : Vec k 2) : ![x 0,x 1] = x := by funext i; fin_cases i <;> rfl
    simp [fill,base]
  right_inv := by
    rintro ⟨a,b,c⟩
    have full (x : Vec k 3) : ![x 0,x 1,x 2] = x := by funext i; fin_cases i <;> rfl
    simp [fill,full]

private def baseMask (ρ p : k) (x : Vec k 2) : Prop := x 0*(x 0-ρ*p)*(x 0+(1-ρ)*p) ≠ 0

private def retainedBase (ρ p : k) : Set (SquareBaseTriple k) :=
  {t ∈ squareBaseMatches k | baseMask ρ p t.1 ∧ baseMask ρ p t.2.1 ∧ baseMask ρ p t.2.2 ∧
    baseMask ρ p (t.1+t.2.1-t.2.2)}

private def squareCorrection (A : Mat k 6) (σ : k) (e : Vec k 6) (x : Vec k 2) : k :=
  -quad A (fun i ↦ σ*(e i*x 1^2))/(σ*x 0)

private theorem squarePhase_fill (A : Mat k 6) (b : Fin 6 → Poly k 2) (d : Poly k 3)
    (σ : k) (e : Vec k 6) (square : ∀ i, b i = C (e i)*X 0^2) (x : Vec k 2) (w : k) :
    inverseMomentPhase A b d σ 0 (fill x w) =
      σ*eval (Fin.snoc x w) d + squareCorrection A σ e x := by
  change σ*eval (fill x w) d - quad A _/(σ*x 0) = _
  have vec : σ • (fun i ↦ eval (momentTail (fill x w)) (b i)) + (0 : Vec k 6) =
      (fun i ↦ σ*(e i*x 1^2)) := by
    funext i
    simp [square,momentTail,fill]
  rw [vec,fill_snoc]
  unfold squareCorrection
  ring

private theorem squareTensor_fill (b : Fin 6 → Poly k 2) (hb : ∀ i, (b i).IsHomogeneous 2)
    (e : Vec k 6) (square : ∀ i, b i = C (e i)*X 0^2) (a b' c : Vec k 2) (W u v : k) :
    (binaryMomentRows b).mulVec (momentTensorDifference (fill a u) (fill b' (W-u)) (fill c v)) =
      signedDifference (fun x ↦ x 1^2/x 0) a b' c • e := by
  have term (x : Vec k 2) (w : k) : (binaryMomentRows b).mulVec (inverseBinaryTensor (fill x w)) =
      (x 1^2/x 0) • e := by
    rw [inverseBinaryTensor,Matrix.mulVec_smul]
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,← binaryMomentRows_eval b hb,square,map_mul,eval_C,map_pow,eval_X]
    change (x 0)⁻¹*(e i*x 1^2) = x 1^2 / x 0 * e i
    ring
  simp only [momentTensorDifference,Matrix.mulVec_add,Matrix.mulVec_sub,fill_fourth,term,
    ← add_smul,← sub_smul,signedDifference]

private theorem squareZeroQuartet_fill [Fintype k] (ψ : AddChar k ℂ) (nontriv : ψ ≠ 1)
    (A : Mat k 6) (b : Fin 6 → Poly k 2) (d : Poly k 3) (σ ρ p : k) (hs : σ ≠ 0)
    (two : (2:k) ≠ 0) (sym : A.IsSymm) (det : A.det ≠ 0) (hb : ∀ i, (b i).IsHomogeneous 2)
    (e : Vec k 6) (ne : e ≠ 0) (square : ∀ i, b i = C (e i)*X 0^2)
    (a b' c : Vec k 2) (W u v : k) :
    zeroInverseQuartet ψ A b d σ ρ p (squareMomentJoin ((a,b',c),W,u,v)) =
      if (a,b',c) ∈ retainedBase ρ p then
        ((Fintype.card k : ℂ)^6 * ψ (signedDifference (squareCorrection A σ e) a b' c)) *
        ψ (σ*(eval (Fin.snoc a u) d+eval (Fin.snoc b' (W-u)) d-
          eval (Fin.snoc c v) d-eval (Fin.snoc (a+b'-c) (W-v)) d))
      else 0 := by
  classical
  change zeroInverseQuartet _ _ _ _ _ _ _ (fill a u,fill b' (W-u),fill c v) = _
  simp only [zeroInverseQuartet_exact ψ nontriv A b d σ ρ p hs two sym det hb,
    squareTensor_fill b hb e square,smul_eq_zero,or_iff_left ne]
  have inv : signedDifference (fun t ↦ (t 0)⁻¹) (fill a u) (fill b' (W-u)) (fill c v) =
      signedDifference (fun t ↦ (t 0)⁻¹) a b' c := rfl
  simp only [inv,fill_fourth]
  let masks := baseMask ρ p a ∧ baseMask ρ p b' ∧ baseMask ρ p c ∧ baseMask ρ p (a+b'-c)
  have domain : (a,b',c) ∈ retainedBase ρ p ↔ masks ∧
      signedDifference (fun t ↦ (t 0)⁻¹) a b' c = 0 ∧ signedDifference (fun x ↦ x 1^2/x 0) a b' c = 0 := by
    have denom {x : Vec k 2} (h : baseMask ρ p x) : x 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h)
    constructor
    · rintro ⟨⟨_,_,_,_,inv,sq⟩,m⟩; exact ⟨m,inv,sq⟩
    · rintro ⟨m,inv,sq⟩
      exact ⟨⟨denom m.1,denom m.2.1,denom m.2.2.1,denom m.2.2.2,inv,sq⟩,m⟩
  change (if masks ∧ _ then _ else _) = _
  simp only [← domain]
  split
  · rw [mul_assoc,← AddChar.map_add_eq_mul]
    congr 2
    unfold signedDifference
    rw [fill_fourth]
    simp_rw [squarePhase_fill A b d σ e square]
    ring
  · rfl

/-- The signed sum left by the six-frequency orthogonality is bounded
by a sum of products of two complete one-dimensional sums. The endpoint
mask is removed only after taking the norm of the product. -/
theorem squareMoment_zeroReduction [Fintype k] (ψ : AddChar k ℂ) (nontriv : ψ ≠ 1)
    (A : Mat k 6) (b : Fin 6 → Poly k 2) (d : Poly k 3) (σ ρ p : k) (hs : σ ≠ 0)
    (two : (2:k) ≠ 0) (sym : A.IsSymm) (det : A.det ≠ 0) (hb : ∀ i, (b i).IsHomogeneous 2)
    (e : Vec k 6) (ne : e ≠ 0) (square : ∀ i, b i = C (e i)*X 0^2) :
    ‖∑ t, zeroInverseQuartet ψ A b d σ ρ p t‖ ≤ residueSize k^6 *
      ∑ t ∈ (squareBaseMatches k).toFinite.toFinset, ∑ W : k,
        ‖squareSignedPairSum ψ d σ W t.1 t.2.1 t.2.2 (t.1+t.2.1-t.2.2)‖ := by
  classical
  let Z := zeroInverseQuartet ψ A b d σ ρ p
  let pair (t : SquareBaseTriple k) (W : k) := squareSignedPairSum ψ d σ W t.1 t.2.1 t.2.2 (t.1+t.2.1-t.2.2)
  let coeff (t : SquareBaseTriple k) := (Fintype.card k : ℂ)^6 *
    ψ (signedDifference (squareCorrection A σ e) t.1 t.2.1 t.2.2)
  let S := (retainedBase ρ p).toFinite.toFinset
  have inner (t : SquareBaseTriple k) (W : k) :
      (∑ u : k, ∑ v : k, Z (squareMomentJoin (t,W,u,v))) =
        if t ∈ S then coeff t * pair t W else 0 := by
    obtain ⟨a,b',c⟩ := t
    simp only [Z,squareZeroQuartet_fill ψ nontriv A b d σ ρ p hs two sym det hb e ne square,
      S,Set.Finite.mem_toFinset]
    split
    · simp only [← Finset.mul_sum,coeff,pair,squareSignedPairSum_double]
    · simp
  have grouped : (∑ t, Z t) = ∑ t ∈ S, ∑ W, coeff t * pair t W := by
    rw [← Equiv.sum_comp squareMomentJoin Z,Fintype.sum_prod_type]
    calc
      _ = ∑ t : SquareBaseTriple k, ∑ W : k, if t ∈ S then coeff t * pair t W else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro W _
        rw [Fintype.sum_prod_type]
        exact inner t W
      _ = ∑ t, if t ∈ S then ∑ W, coeff t * pair t W else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : t ∈ S <;> simp [ht]
      _ = _ := by rw [← Finset.sum_filter]; simp
  rw [grouped]
  calc
    _ ≤ ∑ t ∈ S, ∑ W, ‖coeff t * pair t W‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ = residueSize k^6 * ∑ t ∈ S, ∑ W, ‖pair t W‖ := by
      simp only [coeff,norm_mul,norm_pow,Complex.norm_natCast,AddChar.norm_apply,mul_one,
        ← Finset.mul_sum,residueSize]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by unfold residueSize; positivity) _)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro t ht
        exact (squareBaseMatches k).toFinite.mem_toFinset.mpr
          (((retainedBase ρ p).toFinite.mem_toFinset.mp ht).1)
      · intros; positivity

end DimensionGrowth
