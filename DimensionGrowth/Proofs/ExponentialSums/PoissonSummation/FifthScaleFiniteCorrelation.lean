/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScalePoissonBudget
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxCutoff
public import DimensionGrowth.Proofs.Fourier.ScalarDilation.CenteredScalarPieces
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroFiniteTables

/-! Fifth-scale estimates for the same finitely supported real weight
that enters arithmetic differencing. Both primes remain those of the
prescribed dyadic windows and the set of shifts may be restricted. -/

public noncomputable section
open NumberField MvPolynomial
open scoped Classical SchwartzMap
namespace DimensionGrowth

private theorem dyadicWindows {K : Type} [Field K] [NumberField K] {B M : ℝ}
    (large : max 2 ((2:ℝ)^(Module.finrank ℚ K)*M+1) ≤ B)
    (P Q : Ideal (𝓞 K)) (small : P ∈ primeDyad K (B^(4/5:ℝ)))
    (big : Q ∈ primeDyad K (B^(6/5:ℝ))) :
    let L := B^(1/5:ℝ)
    B ≤ (P.absNorm:ℝ)*L ∧ B*L ≤ (Q.absNorm:ℝ) ∧ (Q.absNorm:ℝ) ≤ 2*B*L ∧
      2^(Module.finrank ℚ K)*(M*B) < (P.absNorm:ℝ)*Q.absNorm := by
  intro L
  have hB := (le_max_left ..).trans large
  have room := (le_max_right ..).trans large
  have bp : 0 < B := by linarith
  have powers : B^(4/5:ℝ)*L=B := by
    change B^(4/5:ℝ)*B^(1/5:ℝ)=B
    rw [←Real.rpow_add bp]; norm_num
  have p₁ : B*L=B^(6/5:ℝ) := by
    change B*B^(1/5:ℝ)=B^(6/5:ℝ)
    rw [mul_comm,←Real.rpow_add_one bp.ne']; norm_num
  have p₂ : B^(4/5:ℝ)*B^(6/5:ℝ)=B*B := by
    rw [←Real.rpow_add bp]
    norm_num [sq]
  refine ⟨powers ▸ mul_le_mul_of_nonneg_right small.2.2.1 (Real.rpow_nonneg bp.le _),
    p₁ ▸ big.2.2.1,?_,?_⟩
  · rw [mul_assoc,p₁]
    exact big.2.2.2
  calc
    (2:ℝ)^Module.finrank ℚ K*(M*B) = (2^Module.finrank ℚ K*M)*B := (mul_assoc ..).symm
    _ < B*B := mul_lt_mul_of_pos_right (by linarith) bp
    _ ≤ (P.absNorm:ℝ)*Q.absNorm := p₂ ▸ mul_le_mul small.2.2.1 big.2.2.1 (Real.rpow_nonneg bp.le _) (by positivity)

/-- The constant and the starting box size precede the ideals, residue
function and row table. The same finite weight works for every retained
subset of integral shifts and for every comparison table on that subset. -/
theorem fifthScaleFiniteCutoffAverage (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n c : ℕ)
    (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ → ℝ) (w : 𝓢(ℝ,ℂ))
    (realWeight : ∀ z, w z=(u z:ℂ)) (M : ℝ) (hM : 1≤M) :
    ∃ C B₀ : ℝ, 0≤C ∧ ∀ B ≥ B₀, ∀ (t : ℝ), 0<t → t^(Module.finrank ℚ K)=B →
      let L := B^(1/5:ℝ)
      let W := fun x : Vec (𝓞 K) n ↦ ∏ i, ∏ j, u ((b.equivFun (x i) j:ℝ)/t)
      (Function.support W).Finite →
      ∀ (P Q : Ideal (𝓞 K)) (_small : P∈primeDyad K (B^(4/5:ℝ)))
        (big : Q∈primeDyad K (B^(6/5:ℝ))), Q≠P →
        letI : Q.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field Q
        ∀ [Fintype (𝓞 K ⧸ Q)] (ψ : AddChar (𝓞 K ⧸ Q) ℂ), ψ≠1 →
        ∀ g : Vec (𝓞 K ⧸ Q) n → ℝ,
          let red := fun x : Vec (𝓞 K) n ↦ (Ideal.Quotient.mk Q) ∘ x
          ∃ f : Vec (𝓞 K) n →₀ ℝ, (∀ x, f x=W x*g (red x)) ∧
            ∀ H : Finset (Vec (𝓞 K) n), (∀ h∈H, ∀ i, h i∈P ∧ integralWidth (h i:K) (M*B)) →
              ∀ V : Vec (𝓞 K ⧸ Q) (n+n) → ℂ, fitsFifth V M c →
              (∀ h∈H, ∀ l, ‖correlationFT ψ (fun y ↦ (g y:ℂ)) (red h) l‖≤‖V (Fin.append (red h) l)‖) →
              (∑ h∈H, |∑ x∈f.support, f (x+h)*f x|)/L^n ≤ C*B^((n:ℝ)-16/5) := by
  obtain ⟨C,cp,phys⟩ := fifthScaleCorrelationAverage budget K n c b w M hM
  refine ⟨C,max 2 ((2:ℝ)^(Module.finrank ℚ K)*M+1),cp,?_⟩
  intro B large t ht vol L W finite P Q small big distinct
  let : P.IsMaximal := small.2.1.isMaximal small.1
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  intro _ ψ nontriv g red
  obtain ⟨loP,loQ,hiQ,apart⟩ := dyadicWindows large P Q small big
  obtain ⟨f,rep,identity⟩ := finiteCutoffCorrelation b u w realWeight Q g t ht finite
  refine ⟨f,rep,?_⟩
  intro H shifts V table on
  have p := phys B t ht ((le_max_left ..).trans large) vol P Q big.1 small.1
    (Ideal.isCoprime_of_isMaximal distinct.symm) loP loQ hiQ apart ψ nontriv H shifts
    (fun y ↦ (g y:ℂ)) V table on
  have finiteNorm (h : Vec (𝓞 K) n) := congrArg norm (identity h)
  simpa only [←finiteNorm,Complex.norm_real,Real.norm_eq_abs] using p

/-- One bump and one support dilation are fixed before the row amplitudes
and shift widths. On shifts outside E the two scalar tables on the actual
endpoint open imply the physical correlation bound used in differencing. -/
theorem fifthScaleCenteredCutoffAverage (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n c d : ℕ)
    (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K)) :
    ∃ (u : ℝ → ℝ) (A : ℝ), 1 ≤ A ∧ (∀ z, 0 ≤ u z ∧ u z ≤ 1) ∧
    ∀ M ≥ (1:ℝ), ∃ C B₀ : ℝ, 0≤C ∧ ∀ B ≥ B₀, ∀ (t : ℝ), 0<t → t^(Module.finrank ℚ K)=B →
      let L := B^(1/5:ℝ)
      let W := fun x : Vec (𝓞 K) n ↦ ∏ i, ∏ j, u ((b.equivFun (x i) j:ℝ)/t)
      ∀ (P Q : Ideal (𝓞 K)), P∈primeDyad K (B^(4/5:ℝ)) →
        ∀ (big : Q∈primeDyad K (B^(6/5:ℝ))), Q≠P →
        letI : Q.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field Q
        ∀ [Fintype (𝓞 K ⧸ Q)] (ψ : AddChar (𝓞 K ⧸ Q) ℂ), ψ≠1 →
        ∀ (F : Poly (𝓞 K ⧸ Q) n) (S : Set (Vec (𝓞 K ⧸ Q) n)),
          let red := fun x : Vec (𝓞 K) n ↦ (Ideal.Quotient.mk Q) ∘ x
          ∃ f : Vec (𝓞 K) n →₀ ℝ, (∀ x, f x=W x*(centered F S (red x)).re) ∧
            (∀ x, (∀ i, integralWidth (x i:K) B) → f x=(centered F S (red x)).re) ∧
            (∀ x∈f.support, ∀ i, integralWidth (x i:K) (A*B)) ∧
            ∀ (E : Set (Vec (𝓞 K ⧸ Q) n)) (H : Finset (Vec (𝓞 K) n)),
              (∀ h∈H, ∀ i, h i∈P ∧ integralWidth (h i:K) (M*B)) → (∀ h∈H, red h∉E) →
              ∀ C₁ C₂ : ℝ, 0≤C₁ → 0≤C₂ → C₁+C₂≤M →
              fitsFifth (fun z ↦ if front z∈E then 0 else scalarPiece ψ F S
                (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C₁ c →
              fitsFifth (fun z ↦ if front z∈E then 0 else scalarPiece ψ F S
                (fun _ _ a r ↦ r≠0 ∧ a = -r) (front z) (back z)) C₂ d →
              (∑ h∈H, |∑ x∈f.support, f (x+h)*f x|)/L^n ≤ C*B^((n:ℝ)-16/5) := by
  obtain ⟨u,w,A,_,hA,realWeight,cut⟩ := integralBasisCutoff b
  refine ⟨u,A,hA,fun z ↦ (realWeight z).2,?_⟩
  intro M hM
  obtain ⟨C,B₀,cp,average⟩ := fifthScaleFiniteCutoffAverage budget K n (c+d) b u w (fun z ↦ (realWeight z).1) M hM
  refine ⟨C,B₀,cp,?_⟩
  intro B large t ht vol L W P Q small big distinct
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  intro _ ψ nontriv F S red
  obtain ⟨finite,inside,outside⟩ := cut n t ht
  rw [vol] at inside outside
  obtain ⟨f,values,row⟩ := average B large t ht vol finite P Q small big distinct ψ nontriv
    (fun x ↦ (centered F S x).re)
  refine ⟨f,values,fun x hx ↦ ?_,fun x hx ↦ ?_,?_⟩
  · rw [values,inside x hx,one_mul]
  · exact outside x (left_ne_zero_of_mul ((values x) ▸ Finsupp.mem_support_iff.mp hx))
  intro E H box off C₁ C₂ pos₁ pos₂ amp first second
  have table := (fitsFifth_add pos₁ pos₂ first second).monoConstant amp
  apply row H box _ table
  intro h hh l
  have frontEq (x y : Vec (𝓞 K ⧸ Q) n) : front (Fin.append x y)=x := funext (Fin.append_left x y)
  have backEq (x y : Vec (𝓞 K ⧸ Q) n) : back (Fin.append x y)=y := funext (Fin.append_right x y)
  have away : (Ideal.Quotient.mk Q) ∘ h ∉ E := off h hh
  simp only [centered_ofReal_re,frontEq,backEq,away,ite_false,centeredCorrelation_scalarSplit ψ nontriv,le_refl]

end DimensionGrowth
